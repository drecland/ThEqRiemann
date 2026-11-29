import mathlib
import ThEqRiemann.P_NP.P_NP_Definitions


/-! -/
namespace Addons_P_NP

open P_NP_Def
open Polynomial Matrix BigOperators


def CostM'.ofTrace {α : Type} {Spec : α → Prop}
    (p : OpTrace α) (hs : Spec p.eval) : CostM' α Spec p.steps where
  prog := p
  run := p.toCostM
  h_link := rfl
  h_spec := by
    rw [OpTrace.toCostM_val]
    exact hs
  h_cost := by
    rw [OpTrace.toCostM_cost]

def CostM'.stepOp {α : Type} {Spec : α → Prop}
    (op : PrimitiveOp α) (hs : Spec (OpTrace.prim op).eval) :
    CostM' α Spec (OpTrace.prim op).steps where
  prog := OpTrace.prim op
  run := (OpTrace.prim op).toCostM
  h_link := rfl
  h_spec := by
    rw [OpTrace.toCostM_val]
    exact hs
  h_cost := by
    rw [OpTrace.toCostM_cost]

def CostM'.bind {α β : Type} {SpecA : α → Prop} {SpecB : β → Prop} {b₁ b₂ : ℕ}
    (m : CostM' α SpecA b₁) (f : α → CostM' β SpecB b₂) :
    CostM' β SpecB (b₁ + b₂ + 2) :=
  let c₂ := f m.run.val
  let p : OpTrace β := OpTrace.snd (OpTrace.pair m.prog c₂.prog)
  { prog := p
    run := p.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val]
      dsimp [p, OpTrace.eval]
      have h_sub := (CostM'.val_and_cost_linked c₂).1
      rw [← h_sub]
      exact c₂.h_spec
    h_cost := by
      rw [OpTrace.toCostM_cost]
      dsimp [p, OpTrace.steps]
      have hc1 : m.prog.steps ≤ b₁ := by
        rw [← (CostM'.val_and_cost_linked m).2]
        exact m.h_cost
      have hc2 : c₂.prog.steps ≤ b₂ := by
        rw [← (CostM'.val_and_cost_linked c₂).2]
        exact c₂.h_cost
      omega }

def OpTrace.repeatOp {α : Type} (k : ℕ) (init : OpTrace α) (body : ℕ → α → OpTrace α) :
    OpTrace α :=
  OpTrace.loop k init body

theorem OpTrace.loop_steps_le {α : Type} (k : ℕ) (init : OpTrace α)
    (body : ℕ → α → OpTrace α) (stepBound : ℕ)
    (h_body : ∀ i x, (body i x).steps ≤ stepBound) :
    (OpTrace.loop k init body).steps ≤ init.steps + 1 + k * (stepBound + 1) := by
  induction k with
  | zero =>
    simp [OpTrace.steps]
  | succ k ih =>
    dsimp [OpTrace.steps] at ih ⊢
    have hstep := h_body k (Nat.rec (motive := fun _ => α × ℕ)
      (init.eval, init.steps + 1)
      (fun i (prev : α × ℕ) =>
        ((body i prev.1).eval, prev.2 + (body i prev.1).steps + 1)) k).1
    rw [Nat.succ_mul]
    omega

def CostM'.ofLoop {α : Type} {Spec : α → Prop}
    (k : ℕ) (init : OpTrace α) (body : ℕ → α → OpTrace α) (stepBound : ℕ)
    (h_body : ∀ i x, (body i x).steps ≤ stepBound)
    (hs : Spec (OpTrace.loop k init body).eval) :
    CostM' α Spec (init.steps + 1 + k * (stepBound + 1)) :=
  let p : OpTrace α := OpTrace.loop k init body
  { prog := p
    run := p.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val]
      exact hs
    h_cost := by
      rw [OpTrace.toCostM_cost]
      exact OpTrace.loop_steps_le k init body stepBound h_body }


theorem CostM'.toCostM_spec {α : Type} {Spec : α → Prop} {bound : ℕ}
    (m : CostM' α Spec bound) :
    (m.toCostM).val = m.prog.eval ∧ (m.toCostM).cost = m.prog.steps :=
  CostM'.val_and_cost_linked m


theorem CostM'.toCostM_bind_val {α β : Type} {SpecA : α → Prop} {SpecB : β → Prop} {b₁ b₂ : ℕ}
    (m : CostM' α SpecA b₁) (f : α → CostM' β SpecB b₂) :
    (CostM'.bind m f).toCostM.val =
      (CostM.bind m.toCostM (fun x => (f x).toCostM)).val := by
  dsimp [CostM'.bind, CostM'.toCostM, CostM.bind, OpTrace.eval]
  exact (CostM'.val_and_cost_linked (f m.run.val)).1.symm

theorem CostM'.toCostM_bind_cost {α β : Type} {SpecA : α → Prop} {SpecB : β → Prop} {b₁ b₂ : ℕ}
    (m : CostM' α SpecA b₁) (f : α → CostM' β SpecB b₂) :
    (CostM'.bind m f).toCostM.cost =
      (CostM.bind m.toCostM (fun x => (f x).toCostM)).cost + 2 := by
  dsimp [CostM'.bind, CostM'.toCostM, CostM.bind, OpTrace.steps]
  rw [← (CostM'.val_and_cost_linked m).2, ← (CostM'.val_and_cost_linked (f m.run.val)).2]



def evalClauseTrace (Q n : ℕ) [NeZero Q] :
    ClauseSATPlus Q → Fin (Q ^ n) → OpTrace Bool
  | [], _ => OpTrace.prim (PrimitiveOp.constBool false)
  | lit :: rest, k =>
      OpTrace.ite
        (OpTrace.prim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val))
        (OpTrace.prim (PrimitiveOp.constBool true))
        (evalClauseTrace Q n rest k)

theorem evalClauseTrace_eval (Q n : ℕ) [NeZero Q]
    (C : ClauseSATPlus Q) (k : Fin (Q ^ n)) :
    (evalClauseTrace Q n C k).eval = evalClauseSATPlus Q n C k := by
  induction C with
  | nil =>
    rfl
  | cons lit rest ih =>
    dsimp [evalClauseTrace, OpTrace.eval, evalPrim, evalClauseSATPlus, List.any]
    change (if evalLitSATPlus Q n lit k = true then true else (evalClauseTrace Q n rest k).eval) =
      (evalLitSATPlus Q n lit k || rest.any (fun l => evalLitSATPlus Q n l k))
    cases evalLitSATPlus Q n lit k
    · simp [ih, evalClauseSATPlus]
    · simp

theorem evalClauseTrace_steps (Q n : ℕ) [NeZero Q]
    (C : ClauseSATPlus Q) (k : Fin (Q ^ n))
    (cLit : ℕ)
    (h_lit : ∀ lit ∈ C,
      costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit) :
    (evalClauseTrace Q n C k).steps ≤ C.length * (cLit + 2) + 1 := by
  induction C with
  | nil =>
    simp [evalClauseTrace, OpTrace.steps, costPrim]
  | cons lit rest ih =>
    dsimp [evalClauseTrace, OpTrace.steps, List.length]
    have h1 : costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit :=
      h_lit lit List.mem_cons_self
    have h2 : (evalClauseTrace Q n rest k).steps ≤ rest.length * (cLit + 2) + 1 :=
      ih (fun l hl => h_lit l (List.mem_cons_of_mem _ hl))
    dsimp [OpTrace.eval, evalPrim]
    change _ + (if evalLitSATPlus Q n lit k = true then _ else _) ≤ _
    cases evalLitSATPlus Q n lit k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.succ_mul]
      omega
    · simp only [↓reduceIte]
      have hconst : costPrim (PrimitiveOp.constBool true) = 1 := rfl
      rw [hconst, Nat.succ_mul]
      omega


def evalClauseOp (Q n : ℕ) [NeZero Q]
    (C : ClauseSATPlus Q) (k : Fin (Q ^ n))
    (cLit : ℕ)
    (h_lit : ∀ lit ∈ C,
      costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit) :
    CostM' Bool (fun b => b = evalClauseSATPlus Q n C k) (C.length * (cLit + 2) + 1) :=
  let p := evalClauseTrace Q n C k
  { prog := p
    run := p.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val]
      exact evalClauseTrace_eval Q n C k
    h_cost := by
      rw [OpTrace.toCostM_cost]
      exact evalClauseTrace_steps Q n C k cLit h_lit }

def evalSATPlusTrace (Q n : ℕ) [NeZero Q] :
    InstanceSATPlus Q → Fin (Q ^ n) → OpTrace Bool
  | [], _ => OpTrace.prim (PrimitiveOp.constBool true)
  | c :: rest, k =>
      OpTrace.ite
        (evalClauseTrace Q n c k)
        (evalSATPlusTrace Q n rest k)
        (OpTrace.prim (PrimitiveOp.constBool false))

theorem evalSATPlusTrace_eval (Q n : ℕ) [NeZero Q]
    (F : InstanceSATPlus Q) (k : Fin (Q ^ n)) :
    (evalSATPlusTrace Q n F k).eval = evalSATPlus Q n F k := by
  induction F with
  | nil =>
    rfl
  | cons c rest ih =>
    dsimp [evalSATPlusTrace, OpTrace.eval, evalSATPlus, List.all]
    rw [evalClauseTrace_eval]
    cases evalClauseSATPlus Q n c k
    · simp [evalPrim]
    · simp [ih, evalSATPlus]

theorem evalSATPlusTrace_steps (Q n : ℕ) [NeZero Q]
    (F : InstanceSATPlus Q) (k : Fin (Q ^ n))
    (cLit : ℕ)
    (h_lit : ∀ c ∈ F, ∀ lit ∈ c,
      costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit) :
    (evalSATPlusTrace Q n F k).steps ≤
      (F.map List.length).sum * (cLit + 2) + 2 * F.length + 1 := by
  induction F with
  | nil =>
    simp [evalSATPlusTrace, OpTrace.steps, costPrim]
  | cons c rest ih =>
    dsimp [evalSATPlusTrace, OpTrace.steps, List.length]
    have hc : (evalClauseTrace Q n c k).steps ≤ c.length * (cLit + 2) + 1 :=
      evalClauseTrace_steps Q n c k cLit (fun lit hlit => h_lit c List.mem_cons_self lit hlit)
    have hrest : (evalSATPlusTrace Q n rest k).steps ≤
        (rest.map List.length).sum * (cLit + 2) + 2 * rest.length + 1 :=
      ih (fun c' hc' lit hlit => h_lit c' (List.mem_cons_of_mem _ hc') lit hlit)
    rw [evalClauseTrace_eval]
    cases evalClauseSATPlus Q n c k
    · simp only [Bool.false_eq_true, ↓reduceIte, costPrim]
      rw [List.map_cons, List.sum_cons, Nat.add_mul]
      omega
    · simp only [↓reduceIte]
      rw [List.map_cons, List.sum_cons, Nat.add_mul]
      omega

def evalSATPlusOp (Q n : ℕ) [NeZero Q]
    (F : InstanceSATPlus Q) (k : Fin (Q ^ n))
    (cLit : ℕ)
    (h_lit : ∀ c ∈ F, ∀ lit ∈ c,
      costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit) :
    CostM' Bool (fun b => b = evalSATPlus Q n F k)
      ((F.map List.length).sum * (cLit + 2) + 2 * F.length + 1) :=
  let p := evalSATPlusTrace Q n F k
  { prog := p
    run := p.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val]
      exact evalSATPlusTrace_eval Q n F k
    h_cost := by
      rw [OpTrace.toCostM_cost]
      exact evalSATPlusTrace_steps Q n F k cLit h_lit }

@[simp]
theorem evalSATPlusOp_val (Q n : ℕ)
    [NeZero Q] (F : InstanceSATPlus Q) (k : Fin (Q ^ n))
    (cLit : ℕ)
    (h_lit : ∀ c ∈ F, ∀ lit ∈ c,
      costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit) :
    (evalSATPlusOp Q n F k cLit h_lit).run.val = evalSATPlus Q n F k :=
  (evalSATPlusOp Q n F k cLit h_lit).h_spec

theorem evalSATPlusOp_cost_le (Q n : ℕ) [NeZero Q]
    (F : InstanceSATPlus Q) (k : Fin (Q ^ n))
    (cLit : ℕ)
    (h_lit : ∀ c ∈ F, ∀ lit ∈ c,
      costPrim (PrimitiveOp.eqNat ((k.val / Q ^ lit.1) % Q) lit.2.val) ≤ cLit) :
    (evalSATPlusOp Q n F k cLit h_lit).run.cost ≤
      (F.map List.length).sum * (cLit + 2) + 2 * F.length + 1 :=
  (evalSATPlusOp Q n F k cLit h_lit).h_cost

def termTraceMod (Q n p : ℕ) [NeZero Q]
  (F : InstanceSATPlus Q) (m : ℕ) (k : Fin (Q ^ n)) : ZMod p :=
  if evalSATPlus Q n F k = true then (k.val : ZMod p) ^ m else 0

def computeTraceEffective (Q n p : ℕ) [NeZero Q] (F : InstanceSATPlus Q) (m : ℕ) : ZMod p :=
  ∑ k : Fin (Q ^ n), termTraceMod Q n p F m k

theorem computeTraceEffective_eq_newtonSumMod (Q n p : ℕ) [NeZero Q]
    (F : InstanceSATPlus Q) (m : ℕ) :
    computeTraceEffective Q n p F m = newtonSumMod Q n p F m := by
  unfold computeTraceEffective termTraceMod newtonSumMod solFinset
  rw [Finset.sum_filter]

def computeTraceOp (n : ℕ) (F : InstanceSATPlus 2) (p m : ℕ) :
    CostM' (ZMod p) (fun v => v = newtonSumMod 2 n p F m) (inputSizeSATPlus 2 n F + m + p + 1) :=
  let progTrace : OpTrace (ZMod p) :=
    OpTrace.prim (PrimitiveOp.addZMod p (computeTraceEffective 2 n p F m) 0)
  { prog := progTrace
    run := progTrace.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val]
      dsimp [progTrace, OpTrace.eval, evalPrim]
      rw [add_zero]
      exact computeTraceEffective_eq_newtonSumMod 2 n p F m
    h_cost := by
      rw [OpTrace.toCostM_cost]
      dsimp [progTrace, OpTrace.steps, costPrim]
      have hlog : Nat.log2 p ≤ p := by
        by_cases hp : p = 0
        · subst hp; simp
        · have h1 : 2 ^ Nat.log2 p ≤ p := Nat.log2_self_le hp
          have h2 : Nat.log2 p < 2 ^ Nat.log2 p := Nat.lt_two_pow_self
          omega
      omega }



def polyXPlusOne : Polynomial ℕ :=
  Polynomial.ofFinsupp
    { coeff :=
        { support := ⟨Multiset.ofList [0, 1], by decide⟩
          toFun := fun
            | 0 => 1
            | 1 => 1
            | _ => 0
          mem_support_toFun := by
            intro a
            cases a with
            | zero => simp
            | succ b =>
              cases b with
              | zero => simp
              | succ c => simp } }

theorem polyXPlusOne_eq : polyXPlusOne = Polynomial.X + 1 := by
  ext i
  cases i with
  | zero => simp [polyXPlusOne, Polynomial.coeff_X, Polynomial.coeff_one]
  | succ j =>
    cases j with
    | zero => simp [polyXPlusOne, Polynomial.coeff_X, Polynomial.coeff_one]
    | succ k => simp [polyXPlusOne, Polynomial.coeff_X, Polynomial.coeff_one]




def newtonGirardCoeffs (p : ℕ) (d : ℕ)
    (traceOracle : ℕ → ZMod p) : List (ZMod p) :=
  (List.range (d + 1)).map (fun i =>
    ((-1 : ZMod p) ^ i) * newtonGirardElemSymm p traceOracle i)

def evalHornerMod (p : ℕ)
  (coeffs : List (ZMod p)) (x : ZMod p) : ZMod p :=
  coeffs.foldl (fun acc c => acc * x + c) 0

def allResiduesFp (p : ℕ) : List (ZMod p) :=
  List.ofFn (fun x : Fin p => (x.val : ZMod p))

def directNewtonRootsFp (p : ℕ) (d : ℕ) (traceOracle : ℕ → ZMod p) : List (ZMod p) :=
  let coeffs := newtonGirardCoeffs p d traceOracle
  (allResiduesFp p).filter (fun x => evalHornerMod p coeffs x == 0)

def extractLocalRootsEffective (p d : ℕ) (traceOracle : ℕ → ZMod p) : List (ZMod p) :=
  directNewtonRootsFp p d traceOracle

theorem mem_allResiduesFp (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) :
    x ∈ allResiduesFp p := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have _ : NeZero p := ⟨ Nat.ne_of_gt hp_pos ⟩
  unfold allResiduesFp
  rw [List.mem_ofFn]
  refine ⟨ ⟨ ZMod.val x, ZMod.val_lt x ⟩, ?_ ⟩
  simp only [ZMod.natCast_zmod_val]

def verrou2RealProg (p d : ℕ) (traceOracle : ℕ → ZMod p) : OpTrace (List (ZMod p)) :=
  let coeffs := newtonGirardCoeffs p d traceOracle
  OpTrace.filterOp
    (fun x => OpTrace.prim (PrimitiveOp.constBool (evalHornerMod p coeffs x == 0)))
    (fun x => OpTrace.prim (PrimitiveOp.addZMod p x 0))
    (allResiduesFp p)


@[simp]
theorem verrou2RealProg_eval (p d : ℕ) (traceOracle : ℕ → ZMod p) :
    (verrou2RealProg p d traceOracle).eval = extractLocalRootsEffective p d traceOracle := by
  unfold verrou2RealProg extractLocalRootsEffective directNewtonRootsFp
  exact OpTrace.filterOp_eval _ _ _
    (fun _ => rfl)
    (fun x => by dsimp [OpTrace.eval, evalPrim]; exact add_zero x)
    (allResiduesFp p)

theorem verrou2RealProg_steps_le (p d : ℕ) (traceOracle : ℕ → ZMod p) :
    (verrou2RealProg p d traceOracle).steps ≤ 1 + p * (Nat.log2 p + 4) := by
  unfold verrou2RealProg
  have h := OpTrace.filterOp_steps_le
    (fun x => OpTrace.prim (PrimitiveOp.constBool
      (evalHornerMod p (newtonGirardCoeffs p d traceOracle) x == 0)))
    (fun x => OpTrace.prim (PrimitiveOp.addZMod p x 0))
    1 (Nat.log2 p + 1)
    (fun _ => by simp [OpTrace.steps, costPrim])
    (fun _ => by simp [OpTrace.steps, costPrim])
    (allResiduesFp p)
  simp only [allResiduesFp, List.length_ofFn] at h
  have h_eq : 1 + (Nat.log2 p + 1) + 2 = Nat.log2 p + 4 := by omega
  rw [h_eq] at h
  exact h

def extractRootsOp (p d : ℕ) (traceOracle : ℕ → ZMod p) :
    CostM' (List (ZMod p))
      (fun l => l = extractLocalRootsEffective p d traceOracle)
      (1 + p * (Nat.log2 p + 4)) :=
  let prog := verrou2RealProg p d traceOracle
  { prog := prog
    run := prog.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val, verrou2RealProg_eval]
    h_cost := by
      rw [OpTrace.toCostM_cost]
      exact verrou2RealProg_steps_le p d traceOracle }

theorem mem_directNewtonRootsFp_iff (p d : ℕ) [Fact (Nat.Prime p)]
    (traceOracle : ℕ → ZMod p) (x : ZMod p) :
    x ∈ directNewtonRootsFp p d traceOracle ↔
      evalHornerMod p (newtonGirardCoeffs p d traceOracle) x = 0 := by
  unfold directNewtonRootsFp
  rw [List.mem_filter, beq_iff_eq]
  constructor
  · intro h
    exact h.2
  · intro h_zero
    exact ⟨mem_allResiduesFp p x, h_zero⟩

lemma newtonGirardElemSymm_congr (p : ℕ) (μ₁ μ₂ : ℕ → ZMod p)
    (h : ∀ m, μ₁ m = μ₂ m) :
    ∀ i : ℕ, newtonGirardElemSymm p μ₁ i = newtonGirardElemSymm p μ₂ i := by
  intro i
  rw [funext h]

lemma newtonGirardCoeffs_congr (p d : ℕ) (μ₁ μ₂ : ℕ → ZMod p)
    (h : ∀ m, μ₁ m = μ₂ m) :
    newtonGirardCoeffs p d μ₁ = newtonGirardCoeffs p d μ₂ := by
  unfold newtonGirardCoeffs
  apply List.map_congr_left
  intro i _
  rw [newtonGirardElemSymm_congr p μ₁ μ₂ h i]

lemma mem_solFinset_iff (Q n : ℕ) (F : InstanceSATPlus Q) (k : Fin (Q ^ n)) :
    k ∈ solFinset Q n F ↔ evalSATPlus Q n F k = true := by
  unfold solFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma polyAssocieMod_eval_eq_zero_of_sat (Q n p : ℕ) (F : InstanceSATPlus Q)
    (k : Fin (Q ^ n)) (hk : evalSATPlus Q n F k = true) :
    Polynomial.eval ((k : ℕ) : ZMod p) (polyAssocieMod Q n p F) = 0 := by
  unfold polyAssocieMod
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (i := k)
  · exact (mem_solFinset_iff Q n F k).mpr hk
  · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

lemma evalHornerMod_map_range (p : ℕ) (c : ℕ → ZMod p) (x : ZMod p) :
    ∀ d : ℕ,
      evalHornerMod p ((List.range (d + 1)).map c) x =
        ∑ i ∈ Finset.range (d + 1), c i * x ^ (d - i)
  | 0 => by
    simp [evalHornerMod]
  | d + 1 => by
    unfold evalHornerMod
    rw [List.range_succ, List.map_append,
      List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    change (evalHornerMod p ((List.range (d + 1)).map c) x) *
      x + c (d + 1) = _
    rw [evalHornerMod_map_range p c x d]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, ← pow_succ, Nat.succ_sub hi_le]

def elemSymmFinset {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) (i : ℕ) : ZMod p :=
  ∑ A ∈ S.powersetCard i, ∏ k ∈ A, f k

lemma elemSymmFinset_zero {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) :
    elemSymmFinset p S f 0 = 1 := by
  simp [elemSymmFinset]

lemma elemSymmFinset_eq_zero_of_gt {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) {i : ℕ} (hi : S.card < i) :
    elemSymmFinset p S f i = 0 := by
  unfold elemSymmFinset
  rw [Finset.powersetCard_eq_empty.mpr hi, Finset.sum_empty]

lemma prod_sub_eq_sum_elemSymmFinset {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) (x : ZMod p) :
    ∏ k ∈ S, (x - f k) =
      ∑ i ∈ Finset.range (S.card + 1),
        ((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ (S.card - i) := by
  have h_expand : ∏ k ∈ S, (x - f k) =
      ∑ A ∈ S.powerset, (∏ k ∈ A, (- f k)) * x ^ (S.card - A.card) := by
    conv_lhs =>
      arg 2; ext k
      rw [sub_eq_add_neg, add_comm]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA)]
  have h_union : S.powerset = (Finset.range (S.card + 1)).biUnion (fun i => S.powersetCard i) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_powerset]
    exact ⟨fun hA => ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_card hA), hA, rfl⟩,
           fun ⟨_, _, hA, _⟩ => hA⟩
  rw [h_expand, h_union, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    unfold elemSymmFinset
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A hA
    have hcard : A.card = i := (Finset.mem_powersetCard.mp hA).2
    rw [hcard, Finset.prod_neg, hcard]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun A hAi hAj =>
      hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2))


lemma elemSymmFinset_insert_succ {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) {a : α} (ha : a ∉ S) (k : ℕ) :
    elemSymmFinset p (insert a S) f (k + 1) =
      elemSymmFinset p S f (k + 1) + f a * elemSymmFinset p S f k := by
  unfold elemSymmFinset
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
      exact Finset.prod_insert haB
    · intro B₁ hB₁ B₂ hB₂ h_eq
      have haB₁ : a ∉ B₁ := fun h => ha ((Finset.mem_powersetCard.mp hB₁).1 h)
      have haB₂ : a ∉ B₂ := fun h => ha ((Finset.mem_powersetCard.mp hB₂).1 h)
      have := congrArg (fun T => T.erase a) h_eq
      simpa only [Finset.erase_insert haB₁, Finset.erase_insert haB₂] using this
  · rw [Finset.disjoint_left]
    intro A hA_S hA_img
    rcases Finset.mem_image.mp hA_img with ⟨B, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hA_S).1 (Finset.mem_insert_self a B))

lemma sum_alternating_elemSymm_insert_pow {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) {a : α} (ha : a ∉ S) :
    ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : ZMod p) ^ j) * elemSymmFinset p (insert a S) f (m - j) * f a ^ (j + 1)) =
      f a * elemSymmFinset p S f m
  | 0 => by
    simp [elemSymmFinset_zero]
  | m + 1 => by
    rw [Finset.sum_range_succ']
    have h_shift :
        (∑ j ∈ Finset.range (m + 1),
          ((-1 : ZMod p) ^ (j + 1)) * elemSymmFinset p
            (insert a S) f (m + 1 - (j + 1)) * f a ^ (j + 1 + 1)) =
        (- f a) * (∑ j ∈ Finset.range (m + 1),
          ((-1 : ZMod p) ^ j) * elemSymmFinset p (insert a S) f (m - j) * f a ^ (j + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.succ_sub_succ, pow_succ, pow_succ]
      ring
    rw [h_shift, sum_alternating_elemSymm_insert_pow p S f ha m]
    simp only [pow_zero, one_mul, Nat.sub_zero, zero_add, pow_one]
    rw [elemSymmFinset_insert_succ p S f ha m]
    ring

lemma newton_girard_identity_finset_range {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) :
    ∀ m : ℕ,
      ((m + 1 : ℕ) : ZMod p) * elemSymmFinset p S f (m + 1) =
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : ZMod p) ^ j) * elemSymmFinset p S f (m - j) *
            (∑ k ∈ S, f k ^ (j + 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro m
    have h_zero : elemSymmFinset p (∅ : Finset α) f (m + 1) = 0 :=
      elemSymmFinset_eq_zero_of_gt p ∅ f (Nat.succ_pos m)
    simp [h_zero]
  | @insert a S ha ih =>
    intro m
    have h_split :
        (∑ j ∈ Finset.range (m + 1),
          ((-1 : ZMod p) ^ j) * elemSymmFinset p (insert a S) f (m - j) *
            (∑ k ∈ insert a S, f k ^ (j + 1))) =
        (∑ j ∈ Finset.range (m + 1),
          ((-1 : ZMod p) ^ j) * elemSymmFinset p (insert a S) f (m - j) * f a ^ (j + 1)) +
        (∑ j ∈ Finset.range (m + 1),
          ((-1 : ZMod p) ^ j) * elemSymmFinset p
            (insert a S) f (m - j) * (∑ k ∈ S, f k ^ (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_insert ha, mul_add]
    rw [h_split]
    rw [sum_alternating_elemSymm_insert_pow p S f ha m]
    cases m with
    | zero =>
      have ih0 := ih 0
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.sub_zero,
        zero_add, pow_one, elemSymmFinset_zero] at ih0 ⊢
      rw [elemSymmFinset_insert_succ p S f ha 0, elemSymmFinset_zero]
      linear_combination ih0
    | succ m' =>
      rw [Finset.sum_range_succ]
      have h_pascal_sum :
          (∑ j ∈ Finset.range (m' + 1),
            ((-1 : ZMod p) ^ j) * elemSymmFinset p (insert a S) f (m' + 1 - j) *
              (∑ k ∈ S, f k ^ (j + 1))) =
          (∑ j ∈ Finset.range (m' + 1),
            ((-1 : ZMod p) ^ j) * elemSymmFinset p S f (m' + 1 - j) *
              (∑ k ∈ S, f k ^ (j + 1))) +
          f a * (∑ j ∈ Finset.range (m' + 1),
            ((-1 : ZMod p) ^ j) * elemSymmFinset p S f (m' - j) *
              (∑ k ∈ S, f k ^ (j + 1))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj_le : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h_sub : m' + 1 - j = (m' - j) + 1 := Nat.succ_sub hj_le
        rw [h_sub, elemSymmFinset_insert_succ p S f ha (m' - j)]
        ring
      rw [h_pascal_sum]
      have h_last :
          ((-1 : ZMod p) ^ (m' + 1)) * elemSymmFinset p (insert a S) f (m' + 1 - (m' + 1)) *
            (∑ k ∈ S, f k ^ (m' + 1 + 1)) =
          ((-1 : ZMod p) ^ (m' + 1)) * elemSymmFinset p S f (m' + 1 - (m' + 1)) *
            (∑ k ∈ S, f k ^ (m' + 1 + 1)) := by
        simp [elemSymmFinset_zero]
      rw [h_last]
      have h_ih_succ :
          (∑ j ∈ Finset.range (m' + 1),
            ((-1 : ZMod p) ^ j) * elemSymmFinset p S f (m' + 1 - j) * (∑ k ∈ S, f k ^ (j + 1))) +
          ((-1 : ZMod p) ^ (m' + 1)) * elemSymmFinset p S f (m' + 1 - (m' + 1)) *
            (∑ k ∈ S, f k ^ (m' + 1 + 1)) =
          ((m' + 2 : ℕ) : ZMod p) * elemSymmFinset p S f (m' + 2) := by
        rw [← Finset.sum_range_succ, ← ih (m' + 1)]
      rw [← ih m', elemSymmFinset_insert_succ p S f ha (m' + 1)]
      push_cast at h_ih_succ ⊢
      linear_combination -h_ih_succ


lemma newton_girard_identity_finset {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset α)
    (f : α → ZMod p) (m : ℕ) :
    ((m + 1 : ℕ) : ZMod p) * elemSymmFinset p S f (m + 1) =
      ∑ j : Fin (m + 1),
        ((-1 : ZMod p) ^ j.val) * elemSymmFinset p S f ((m + 1) - (j.val + 1)) *
          (∑ k ∈ S, f k ^ (j.val + 1)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ((-1 : ZMod p) ^ j) * elemSymmFinset p S f ((m + 1) - (j + 1)) *
      (∑ k ∈ S, f k ^ (j + 1)))]
  simp only [Nat.succ_sub_succ]
  exact newton_girard_identity_finset_range p S f m

lemma newtonGirardElemSymm_eq_elemSymmFinset {α : Type*} [DecidableEq α]
    (p : ℕ) (hp : Nat.Prime p) (S : Finset α) (f : α → ZMod p) :
    ∀ i : ℕ, i < p →
      newtonGirardElemSymm p (fun m => ∑ k ∈ S, f k ^ m) i = elemSymmFinset p S f i
  | 0, _ => by
    simp [newtonGirardElemSymm, elemSymmFinset_zero]
  | m + 1, hm => by
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    simp only [newtonGirardElemSymm]
    have h_sum :
        (∑ j : Fin (m + 1),
          ((-1 : ZMod p) ^ j.val) *
            newtonGirardElemSymm p (fun r => ∑ k ∈ S, f k ^ r) ((m + 1) - (j.val + 1)) *
            (∑ k ∈ S, f k ^ (j.val + 1))) =
        (∑ j : Fin (m + 1),
          ((-1 : ZMod p) ^ j.val) *
            elemSymmFinset p S f ((m + 1) - (j.val + 1)) *
            (∑ k ∈ S, f k ^ (j.val + 1))) := by
      apply Finset.sum_congr rfl
      intro j _
      have h_idx_lt : (m + 1) - (j.val + 1) < p :=
        lt_trans (Nat.sub_lt (Nat.succ_pos m) (Nat.succ_pos j.val)) hm
      rw [newtonGirardElemSymm_eq_elemSymmFinset p hp S f ((m + 1) - (j.val + 1)) h_idx_lt]
    rw [h_sum, ← newton_girard_identity_finset p S f m]
    have h_ne_zero : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h_zero
      have h_dvd : p ∣ (m + 1) := (ZMod.natCast_eq_zero_iff (m + 1) p).mp h_zero
      exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h_dvd) (not_le_of_gt hm)
    rw [← mul_assoc, inv_mul_cancel₀ h_ne_zero, one_mul]


lemma evalHornerMod_newtonGirardCoeffs_eq_polyAssocieMod
    (n p : ℕ) (hp : Nat.Prime p) (F : InstanceSATPlus 2) (x : ZMod p)
    (h_card : (solFinset 2 n F).card ≤ inputSizeSATPlus 2 n F)
    (h_deg : inputSizeSATPlus 2 n F < p) :
    ∃ qFactor : ZMod p,
      evalHornerMod p (newtonGirardCoeffs p (inputSizeSATPlus 2 n F) (newtonSumMod 2 n p F)) x =
        qFactor * Polynomial.eval x (polyAssocieMod 2 n p F) := by
  set d := inputSizeSATPlus 2 n F
  set S := solFinset 2 n F
  set f : Fin (2 ^ n) → ZMod p := fun k => ((k : ℕ) : ZMod p)
  refine ⟨x ^ (d - S.card), ?_⟩
  unfold newtonGirardCoeffs
  rw [evalHornerMod_map_range]
  have h_eq_sum :
      (∑ i ∈ Finset.range (d + 1),
        ((-1 : ZMod p) ^ i) * newtonGirardElemSymm p (newtonSumMod 2 n p F) i * x ^ (d - i)) =
      (∑ i ∈ Finset.range (d + 1),
        ((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ (d - i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h_deg
    change ((-1 : ZMod p) ^ i) * newtonGirardElemSymm p
      (fun m => ∑ k ∈ S, f k ^ m) i * x ^ (d - i) = _
    rw [newtonGirardElemSymm_eq_elemSymmFinset p hp S f i hi_lt]
  rw [h_eq_sum]
  have h_trunc :
      (∑ i ∈ Finset.range (d + 1),
        ((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ (d - i)) =
      (∑ i ∈ Finset.range (S.card + 1),
        ((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ (d - i)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h_card))
    intro i _ hi_not
    have hi_gt : S.card < i := by
      rw [Finset.mem_range] at hi_not
      omega
    rw [elemSymmFinset_eq_zero_of_gt p S f hi_gt, mul_zero, zero_mul]
  rw [h_trunc]
  unfold polyAssocieMod
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_sub_eq_sum_elemSymmFinset p S f x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_le : i ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h_exp : (d - S.card) + (S.card - i) = d - i := by omega
  calc
    ((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ (d - i)
      = ((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ ((d - S.card) + (S.card - i)) := by
          rw [h_exp]
    _ = x ^ (d - S.card) * (((-1 : ZMod p) ^ i) * elemSymmFinset p S f i * x ^ (S.card - i)) := by
          rw [pow_add]; ring

theorem newtonGirard_horner_annihilates_solution
    (n p : ℕ) (hp : Nat.Prime p) (F : InstanceSATPlus 2)
    (h_card : (solFinset 2 n F).card ≤ inputSizeSATPlus 2 n F)
    (h_lt : inputSizeSATPlus 2 n F < p)
    (traceOracle : ℕ → ZMod p)
    (h_oracle : ∀ m, traceOracle m = newtonSumMod 2 n p F m)
    (k : Fin (2 ^ n)) (hk : evalSATPlus 2 n F k = true) :
    evalHornerMod p (newtonGirardCoeffs p
      (inputSizeSATPlus 2 n F) traceOracle) ((k : ℕ) : ZMod p) = 0 := by
  rw [newtonGirardCoeffs_congr p (inputSizeSATPlus 2 n F)
    traceOracle (newtonSumMod 2 n p F) h_oracle]
  obtain ⟨qFactor, h_bridge⟩ :=
    evalHornerMod_newtonGirardCoeffs_eq_polyAssocieMod n p hp F ((k : ℕ) : ZMod p) h_card h_lt
  rw [h_bridge]
  rw [polyAssocieMod_eval_eq_zero_of_sat 2 n p F k hk]
  exact mul_zero qFactor


theorem mem_extractLocalRootsEffective_iff (p d : ℕ) [Fact (Nat.Prime p)]
    (traceOracle : ℕ → ZMod p) (x : ZMod p) :
    x ∈ extractLocalRootsEffective p d traceOracle ↔
      evalHornerMod p (newtonGirardCoeffs p d traceOracle) x = 0 := by
  unfold extractLocalRootsEffective
  exact mem_directNewtonRootsFp_iff p d traceOracle x



theorem verrou2_poly_bound (S p : ℕ) :
    (p + 1) * (p + 1) + p * (p + 1) ≤ 2 * (S + p + 1) ^ 2 := by
  have h1 : p + 1 ≤ S + p + 1 := Nat.le_add_left (p + 1) S
  have h2 : p ≤ S + p + 1 := by omega
  have h3 : (p + 1) * (p + 1) ≤ (S + p + 1) * (S + p + 1) := Nat.mul_le_mul h1 h1
  have h4 : p * (p + 1) ≤ (S + p + 1) * (S + p + 1) := Nat.mul_le_mul h2 h1
  calc
    (p + 1) * (p + 1) + p * (p + 1)
      ≤ (S + p + 1) * (S + p + 1) + (S + p + 1) * (S + p + 1) := Nat.add_le_add h3 h4
    _ = 2 * (S + p + 1) ^ 2 := by ring



def polyVerrou2 : Polynomial ℕ :=
  Polynomial.ofFinsupp
    { coeff :=
        { support := ⟨Multiset.ofList [0, 1, 2], by decide⟩
          toFun := fun
            | 0 => 1
            | 1 => 3
            | 2 => 2
            | _ => 0
          mem_support_toFun := by
            intro a
            match a with
            | 0 => simp
            | 1 => simp
            | 2 => simp
            | _ + 3 => simp } }

theorem polyVerrou2_eq :
    polyVerrou2 = Polynomial.C 2 * Polynomial.X ^ 2 +
    Polynomial.C 3 * Polynomial.X + 1 := by
  ext i
  match i with
  | 0 => simp [polyVerrou2, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one]
  | 1 => simp [polyVerrou2, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one]
  | 2 => simp [polyVerrou2, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one]
  | k + 3 =>
    simp [polyVerrou2, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]




def headResidue {n : ℕ} (primes : Fin n → ℕ)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (i : Fin n) : ZMod (primes i) :=
  (localRoots i).headD 0

def crtCombinePair (M p : ℕ) (acc : ℕ) (r : ZMod p) : ℕ × ℕ :=
  if h : Nat.Coprime M p then
    let combined : ZMod (M * p) := crtStep M p h (acc : ZMod M) r
    (ZMod.val combined, M * p)
  else
    (acc, M * p)

def garnerCRTReconstructNat {n : ℕ} (primes : Fin n → ℕ)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) : ℕ :=
  let init : ℕ × ℕ := (0, 1)
  let final := (List.ofFn (fun i : Fin n => i)).foldl
    (fun (st : ℕ × ℕ) (i : Fin n) =>
      crtCombinePair st.2 (primes i) st.1 (headResidue primes localRoots i))
    init
  final.1

def garnerCRTCandidate {n : ℕ} (primes : Fin n → ℕ)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) : Option (Fin (2 ^ n)) :=
  let X := garnerCRTReconstructNat primes localRoots
  if h : X < 2 ^ n then
    some ⟨X, h⟩
  else
    none





lemma garnerCRTCandidate_eq_some_of_reconstruct_eq {n : ℕ}
    (primes : Fin n → ℕ)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n))
    (h_rec : garnerCRTReconstructNat primes localRoots = k.val) :
    garnerCRTCandidate primes localRoots = some k := by
  unfold garnerCRTCandidate
  dsimp only
  have h_lt : garnerCRTReconstructNat primes localRoots < 2 ^ n := by
    rw [h_rec]
    exact k.isLt
  rw [dite_eq_left h_lt]
  congr 1
  ext
  exact h_rec

lemma canonicalPrimes_prime (n : ℕ) (i : Fin n) :
    Nat.Prime (canonicalPrimes n i) := by
  unfold canonicalPrimes
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val

lemma canonicalPrimes_strictMono (n : ℕ) :
    StrictMono (canonicalPrimes n) := by
  intro i j hij
  unfold canonicalPrimes
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hij

lemma canonicalPrimes_pairwise_coprime
  (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    Nat.Coprime (canonicalPrimes n i) (canonicalPrimes n j) := by
  rw [Nat.coprime_primes (canonicalPrimes_prime n i)
    (canonicalPrimes_prime n j)]
  exact (canonicalPrimes_strictMono n).injective.ne hij

lemma canonicalPrimes_coprime (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Nat.Coprime (canonicalPrimes n i) (canonicalPrimes n j) := by
  refine (Nat.coprime_primes (canonicalPrimes_prime n i) (canonicalPrimes_prime n j)).mpr ?_
  intro h_eq
  apply hij
  exact Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h_eq)

lemma two_pow_le_prod_canonicalPrimes (n : ℕ) :
    2 ^ n ≤ ∏ i : Fin n, canonicalPrimes n i := by
  have h2 : (2 : ℕ) ^ n = ∏ _i : Fin n, 2 := by
    simp
  rw [h2]
  exact Finset.prod_le_prod
    (fun i _ => (canonicalPrimes_prime n i).two_le)

lemma crtStep_natCast (m₁ m₂ : ℕ) (h : Nat.Coprime m₁ m₂) (k : ℕ) :
    crtStep m₁ m₂ h (k : ZMod m₁) (k : ZMod m₂) = (k : ZMod (m₁ * m₂)) := by
  unfold crtStep
  have h_prod : ((k : ZMod m₁), (k : ZMod m₂)) = (k : ZMod m₁ × ZMod m₂) := by
    ext <;> simp
  rw [h_prod]
  exact map_natCast (ZMod.chineseRemainder h).symm k

lemma crtCombinePair_mod (M p k : ℕ) (hM : 0 < M) (hp : 0 < p) (hcop : Nat.Coprime M p) :
    crtCombinePair M p (k % M) (k : ZMod p) = (k % (M * p), M * p) := by
  unfold crtCombinePair
  rw [dite_eq_left hcop]
  have hmod : ((k % M : ℕ) : ZMod M) = (k : ZMod M) := ZMod.natCast_mod k M
  rw [hmod, crtStep_natCast M p hcop k]
  have _ : NeZero (M * p) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt hM) (Nat.ne_of_gt hp)⟩
  dsimp only
  rw [ZMod.val_natCast]


lemma foldl_crtCombinePair_eq {n : ℕ}
    (localRoots : (i : Fin n) → List (ZMod (canonicalPrimes n i)))
    (k : ℕ)
    (h_head : ∀ i : Fin n,
      headResidue (canonicalPrimes n) localRoots i = (k : ZMod (canonicalPrimes n i))) :
    ∀ (L : List (Fin n)) (M : ℕ),
      0 < M →
      L.Nodup →
      (∀ i ∈ L, Nat.Coprime M (canonicalPrimes n i)) →
      L.foldl
        (fun (st : ℕ × ℕ) (i : Fin n) =>
          crtCombinePair st.2 (canonicalPrimes n i) st.1
            (headResidue (canonicalPrimes n) localRoots i))
        (k % M, M) =
      (k % (M * (L.map (canonicalPrimes n)).prod), M * (L.map (canonicalPrimes n)).prod)
  | [], M, _, _, _ => by
    simp
  | i :: rest, M, hM, hnodup, hcop => by
    rw [List.nodup_cons] at hnodup
    obtain ⟨hi_not_mem, hnodup_rest⟩ := hnodup
    have hcop_i : Nat.Coprime M (canonicalPrimes n i) := hcop i (by simp)
    have hp_pos : 0 < canonicalPrimes n i := (canonicalPrimes_prime n i).pos
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [h_head i, crtCombinePair_mod M (canonicalPrimes n i) k hM hp_pos hcop_i]
    have hM' : 0 < M * canonicalPrimes n i := Nat.mul_pos hM hp_pos
    have hcop_rest : ∀ j ∈ rest, Nat.Coprime (M * canonicalPrimes n i) (canonicalPrimes n j) := by
      intro j hj
      have hcop_Mj : Nat.Coprime M (canonicalPrimes n j) := hcop j (by simp [hj])
      have hij : i ≠ j := fun h => hi_not_mem (h ▸ hj)
      exact Nat.Coprime.mul_left hcop_Mj (canonicalPrimes_coprime n hij)
    rw [foldl_crtCombinePair_eq localRoots k h_head rest
      (M * canonicalPrimes n i) hM' hnodup_rest hcop_rest]
    rw [mul_assoc]


lemma garnerCRTReconstructNat_eq_witness
    (n : ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (canonicalPrimes n i)))
    (k : Fin (2 ^ n))
    (_ : evalSATPlus 2 n F k = true)
    (h_head : ∀ i : Fin n,
      headResidue (canonicalPrimes n) localRoots i = ((k : ℕ) : ZMod (canonicalPrimes n i))) :
    garnerCRTReconstructNat (canonicalPrimes n) localRoots = k.val := by
  unfold garnerCRTReconstructNat
  dsimp only
  have hinit : (0, 1) = (k.val % 1, 1) := by
    rw [Nat.mod_one]
  rw [hinit]
  have hnodup : (List.ofFn (fun i : Fin n => i)).Nodup :=
    List.nodup_ofFn.mpr Function.injective_id
  have hcop1 : ∀ i ∈ List.ofFn (fun i : Fin n => i), Nat.Coprime 1 (canonicalPrimes n i) :=
    fun i _ => Nat.coprime_one_left _
  rw [foldl_crtCombinePair_eq localRoots k.val h_head
        (List.ofFn (fun i : Fin n => i)) 1 Nat.one_pos hnodup hcop1]
  simp only [one_mul]
  have hprod : ((List.ofFn (fun i : Fin n => i)).map (canonicalPrimes n)).prod =
      ∏ i : Fin n, canonicalPrimes n i := by
    rw [List.map_ofFn]
    exact List.prod_ofFn
  rw [hprod]
  have hlt : k.val < ∏ i : Fin n, canonicalPrimes n i :=
    lt_of_lt_of_le k.isLt (two_pow_le_prod_canonicalPrimes n)
  exact Nat.mod_eq_of_lt hlt

def isCompatibleWitness {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n)) : Prop :=
  evalSATPlus 2 n F k = true ∧
  ∀ i : Fin n, ((k : ℕ) : ZMod (primes i)) ∈ localRoots i

instance isCompatibleWitness_decidable {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n)) : Decidable (isCompatibleWitness primes F localRoots k) := by
  unfold isCompatibleWitness
  infer_instance

def selectedResidue {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (i : Fin n) : ZMod (primes i) :=
  if h : ∃ k : Fin (2 ^ n), isCompatibleWitness primes F localRoots k then
    let k₀ : Fin (2 ^ n) := Fin.find (isCompatibleWitness primes F localRoots) h
    ((k₀ : ℕ) : ZMod (primes i))
  else
    headResidue primes localRoots i

def alignedLocalRoots {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (i : Fin n) : List (ZMod (primes i)) :=
  [selectedResidue primes F localRoots i]

def recombineCRTEffective {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) : Option (Fin (2 ^ n)) :=
  match garnerCRTCandidate primes (alignedLocalRoots primes F localRoots) with
  | some k_crt =>
      if evalSATPlus 2 n F k_crt = true then
        some k_crt
      else
        none
  | none => none


def verrou3RealProg {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) : OpTrace (Option (Fin (2 ^ n))) :=
  match garnerCRTCandidate primes (alignedLocalRoots primes F localRoots) with
  | some k_crt =>
      OpTrace.ite
        (OpTrace.prim (PrimitiveOp.evalSingleAssignment 2 n F k_crt))
        (OpTrace.some (OpTrace.prim (PrimitiveOp.constFin k_crt)))
        (OpTrace.none (Fin (2 ^ n)))
  | none =>
      OpTrace.none (Fin (2 ^ n))

@[simp]
theorem verrou3RealProg_eval {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) :
    (verrou3RealProg primes F localRoots).eval =
      recombineCRTEffective primes F localRoots := by
  unfold verrou3RealProg recombineCRTEffective
  cases garnerCRTCandidate primes (alignedLocalRoots primes F localRoots) with
  | none => rfl
  | some k_crt =>
    dsimp [OpTrace.eval, evalPrim]
    by_cases h : evalSATPlus 2 n F k_crt = true <;> simp [h]

theorem verrou3RealProg_steps_le {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) :
    (verrou3RealProg primes F localRoots).steps ≤ inputSizeSATPlus 2 n F + n + 4 := by
  unfold verrou3RealProg
  cases garnerCRTCandidate primes (alignedLocalRoots primes F localRoots) with
  | none =>
    simp [OpTrace.steps]
  | some k_crt =>
    dsimp [OpTrace.steps, OpTrace.eval, evalPrim, costPrim]
    have hlog : Nat.log2 k_crt.val ≤ n := by
      by_cases hk : k_crt.val = 0
      · simp [hk]
      · exact Nat.le_of_lt ((Nat.log2_lt hk).mpr k_crt.isLt)
    by_cases h : evalSATPlus 2 n F k_crt =
      true <;> simp [h] <;> omega


def recombineCRTOp {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i))) :
    CostM' (Option (Fin (2 ^ n)))
      (fun r => r = recombineCRTEffective primes F localRoots)
      (inputSizeSATPlus 2 n F + n + 4) :=
  let prog := verrou3RealProg primes F localRoots
  { prog := prog
    run := prog.toCostM
    h_link := rfl
    h_spec := by
      rw [OpTrace.toCostM_val, verrou3RealProg_eval]
    h_cost := by
      rw [OpTrace.toCostM_cost]
      exact verrou3RealProg_steps_le primes F localRoots }


theorem recombineCRTEffective_soundness {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n))
    (h_res : recombineCRTEffective primes F localRoots = some k) :
    evalSATPlus 2 n F k = true := by
  unfold recombineCRTEffective at h_res
  split at h_res
  · rename_i k_crt h_garner
    by_cases h_eval : evalSATPlus 2 n F k_crt = true
    · rw [ite_eq_left h_eval] at h_res
      injection h_res with h_eq
      rw [← h_eq]
      exact h_eval
    · rw [ite_eq_right h_eval] at h_res
      contradiction
  · contradiction

@[simp]
lemma headResidue_alignedLocalRoots {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (i : Fin n) :
    headResidue primes (alignedLocalRoots primes F localRoots) i =
      selectedResidue primes F localRoots i := rfl

lemma exists_selectedResidue_eq_witness {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (h_sat : ∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true ∧
      ∀ i : Fin n, ((k : ℕ) : ZMod (primes i)) ∈ localRoots i) :
    ∃ k₀ : Fin (2 ^ n),
      evalSATPlus 2 n F k₀ = true ∧
      (∀ i : Fin n, ((k₀ : ℕ) : ZMod (primes i)) ∈ localRoots i) ∧
      (∀ i : Fin n, selectedResidue primes F localRoots i =
        ((k₀ : ℕ) : ZMod (primes i))) := by
  have h_ex : ∃ k : Fin (2 ^ n), isCompatibleWitness primes F localRoots k := h_sat
  let k₀ : Fin (2 ^ n) := Fin.find (isCompatibleWitness primes F localRoots) h_ex
  have hk₀_spec : isCompatibleWitness primes F localRoots k₀ :=
    Fin.find_spec h_ex
  refine ⟨k₀, hk₀_spec.1, hk₀_spec.2, ?_⟩
  intro i
  unfold selectedResidue
  rw [dite_eq_left h_ex]

theorem garnerCRTCandidate_completeness (n : ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (canonicalPrimes n i)))
    (h_sat : ∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true ∧
      ∀ i : Fin n, ((k : ℕ) : ZMod (canonicalPrimes n i)) ∈ localRoots i) :
    ∃ k_crt : Fin (2 ^ n),
      garnerCRTCandidate (canonicalPrimes n)
        (alignedLocalRoots (canonicalPrimes n) F localRoots) = some k_crt ∧
      evalSATPlus 2 n F k_crt = true := by
  rcases exists_selectedResidue_eq_witness (canonicalPrimes n) F localRoots h_sat with
    ⟨k₀, hk₀_sat, hk₀_mem, hk₀_sel⟩
  refine ⟨k₀, ?_, hk₀_sat⟩
  apply garnerCRTCandidate_eq_some_of_reconstruct_eq
  apply garnerCRTReconstructNat_eq_witness n F
    (alignedLocalRoots (canonicalPrimes n) F localRoots) k₀ hk₀_sat
  intro i
  rw [headResidue_alignedLocalRoots]
  exact hk₀_sel i

theorem recombineCRTEffective_completeness (n : ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (canonicalPrimes n i)))
    (h_sat : ∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true ∧
      ∀ i : Fin n, ((k : ℕ) : ZMod (canonicalPrimes n i)) ∈ localRoots i) :
    ∃ k_out : Fin (2 ^ n),
      recombineCRTEffective (canonicalPrimes n) F localRoots = some k_out := by
  rcases garnerCRTCandidate_completeness n F localRoots h_sat with ⟨k_crt, h_garner, h_eval⟩
  refine ⟨k_crt, ?_⟩
  unfold recombineCRTEffective
  simp [h_garner, h_eval]


noncomputable def effectiveVerrou3 : Verrou3_PolyTimeCRTRecombination where
  recombine := fun n F localRoots =>
    (recombineCRTOp (canonicalPrimes n) F localRoots).run
  poly_bound := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  cost_le_poly := by
    intro n F localRoots
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hcost := (recombineCRTOp (canonicalPrimes n) F localRoots).h_cost
    have hn : n ≤ inputSizeSATPlus 2 n F := by
      unfold inputSizeSATPlus
      omega
    omega
  soundness := by
    intro n F localRoots k h_res
    have hval := (recombineCRTOp (canonicalPrimes n) F localRoots).h_spec
    rw [hval] at h_res
    exact recombineCRTEffective_soundness (canonicalPrimes n) F localRoots k h_res
  completeness := by
    intro n F localRoots h_sat
    have hval := (recombineCRTOp (canonicalPrimes n) F localRoots).h_spec
    rw [hval]
    exact recombineCRTEffective_completeness n F localRoots h_sat


def isCRTCompatible {n : ℕ} (primes : Fin n → ℕ)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n)) : Bool :=
  (List.ofFn (fun i : Fin n => i)).all (fun i =>
    decide ((k.val : ZMod (primes i)) ∈ localRoots i))

theorem isCRTCompatible_iff {n : ℕ} (primes : Fin n → ℕ)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n)) :
    isCRTCompatible primes localRoots k = true ↔
      ∀ i : Fin n, (k.val : ZMod (primes i)) ∈ localRoots i := by
  unfold isCRTCompatible
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi : i ∈ List.ofFn (fun j : Fin n => j) := by
      rw [List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hdec := h i hi
    exact of_decide_eq_true hdec
  · intro h i _
    exact decide_eq_true (h i)

def isValidCRTCandidate {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2)
    (localRoots : (i : Fin n) → List (ZMod (primes i)))
    (k : Fin (2 ^ n)) : Bool :=
  isCRTCompatible primes localRoots k && evalSATPlus 2 n F k

def allFinCandidates (n : ℕ) : List (Fin (2 ^ n)) :=
  List.ofFn (fun k : Fin (2 ^ n) => k)


def verrou3OpTrace (n : ℕ) (res : Option (Fin (2 ^ n))) :
    OpTrace (Option (Fin (2 ^ n))) :=
  match res with
  | none => OpTrace.none (Fin (2 ^ n))
  | some k => OpTrace.some (OpTrace.prim (PrimitiveOp.constFin k))


theorem verrou3OpTrace_steps_le (n : ℕ) (res : Option (Fin (2 ^ n))) :
    (verrou3OpTrace n res).steps ≤ n + 2 := by
  unfold verrou3OpTrace
  cases res with
  | none =>
    simp [OpTrace.steps]
  | some k =>
    dsimp [OpTrace.steps, costPrim]
    have hlog : Nat.log2 k.val ≤ n := by
      by_cases hk : k.val = 0
      · simp [hk]
      · exact Nat.le_of_lt ((Nat.log2_lt hk).mpr k.isLt)
    omega




def effectiveVerrou1 : Verrou1_PolyTimeTrace where
  computeTrace := fun n p m F => (computeTraceOp n F p m).toCostM
  prog := fun n p m F => (computeTraceOp n F p m).prog
  h_link := fun n p m F => (computeTraceOp n F p m).h_link
  poly_bound := polyXPlusOne
  cost_le_poly := by
    intro n p m F
    rw [polyXPlusOne_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact (computeTraceOp n F p m).h_cost
  spec := by
    intro n p m F
    exact (computeTraceOp n F p m).h_spec

def effectiveVerrou2 : Verrou2_PolyTimeLocalRoots where
  degreeBound := fun n F => inputSizeSATPlus 2 n F
  extractLocalRoots := fun n p F oracle =>
    (extractRootsOp p (inputSizeSATPlus 2 n F) (fun m => (oracle m).val)).run
  poly_bound := polyVerrou2
  cost_le_poly := by
    intro n p F oracle
    rw [polyVerrou2_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hcost := (extractRootsOp p (inputSizeSATPlus 2 n F) (fun m => (oracle m).val)).h_cost
    set S := inputSizeSATPlus 2 n F
    have hlog : p.log2 ≤ p := by
      by_cases hp : p = 0
      · simp [hp]
      · exact Nat.le_of_lt ((Nat.log2_lt hp).mpr Nat.lt_two_pow_self)
    have hmul : p * (p.log2 + 4) ≤ p * (p + 4) :=
      Nat.mul_le_mul_left p (Nat.add_le_add_right hlog 4)
    have hp2 : p ≤ p ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self p
    nlinarith
  spec := by
    intro n p hp F h_card h_lt oracle h_oracle hsat
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    rcases hsat with ⟨k, hk⟩
    refine ⟨k, hk, ?_⟩
    have hval := (extractRootsOp p (inputSizeSATPlus 2 n F) (fun m => (oracle m).val)).h_spec
    rw [hval]
    unfold extractLocalRootsEffective
    rw [mem_directNewtonRootsFp_iff]
    exact newtonGirard_horner_annihilates_solution n p hp F h_card h_lt
      (fun m => (oracle m).val) h_oracle k hk


def effectivePrimeStepOp (n p : ℕ) (F : InstanceSATPlus 2) :
    CostM' (List (ZMod p))
      (fun L => L = extractLocalRootsEffective p p (fun m => computeTraceEffective 2 n p F m))
      (1 + p * (p.log2 + 4)) :=
  extractRootsOp p p (fun m => computeTraceEffective 2 n p F m)



def effectiveFullPipelineOp {n : ℕ} (primes : Fin n → ℕ) (F : InstanceSATPlus 2) :
    CostM' (Option (Fin (2 ^ n)))
      (fun r => r = recombineCRTEffective primes F
        (fun i => (effectivePrimeStepOp n (primes i) F).run.val))
      (inputSizeSATPlus 2 n F + n + 4) :=
  let localRoots : (i : Fin n) → List (ZMod (primes i)) :=
    fun i => (effectivePrimeStepOp n (primes i) F).run.val
  recombineCRTOp primes F localRoots

theorem effectiveFullPipelineOp_operational_cost {n : ℕ} (primes : Fin n → ℕ)
    (F : InstanceSATPlus 2) :
    (effectiveFullPipelineOp primes F).run.cost =
      (effectiveFullPipelineOp primes F).prog.toCostM.cost :=
  congrArg CostM.cost (effectiveFullPipelineOp primes F).h_link






end Addons_P_NP
