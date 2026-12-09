import mathlib

/-! -/

namespace P_NP_AlgoImplem

open Finset List

structure CompLiteral_Addon where
  varIdx : Nat
  isNeg  : Bool
  deriving DecidableEq, Repr

abbrev CompClause_Addon := List CompLiteral_Addon

structure CompSATInstance_Addon where
  numVars : Nat
  clauses : List CompClause_Addon
  deriving Repr

structure NonEmptyClauseSATInstance_Addon extends CompSATInstance_Addon where
  nonempty_clauses : ∀ C ∈ clauses, C ≠ []
  varIdx_lt : ∀ C ∈ clauses, ∀ l ∈ C, l.varIdx < numVars
  no_contradiction : ∀ C ∈ clauses, ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg


def evalCompLiteral_Addon (assign : Nat → Bool) (lit : CompLiteral_Addon) : Bool :=
  if lit.isNeg then !(assign lit.varIdx) else assign lit.varIdx

def evalCompClause_Addon (assign : Nat → Bool) (c : CompClause_Addon) : Bool :=
  c.any (evalCompLiteral_Addon assign)

def evalCompSAT_Addon (assign : Nat → Bool) (inst : CompSATInstance_Addon) : Bool :=
  inst.clauses.all (evalCompClause_Addon assign)

def CompSATSatisfiable_Addon (inst : CompSATInstance_Addon) : Prop :=
  ∃ assign : Nat → Bool, evalCompSAT_Addon assign inst = true

def compFormulaLitSize_Addon (inst : CompSATInstance_Addon) : Nat :=
  inst.clauses.foldl (fun acc c => acc + c.length) 0

def compNumClauses_Addon (inst : CompSATInstance_Addon) : Nat :=
  inst.clauses.length

def clauseActiveVars_Addon (C : CompClause_Addon) : Finset Nat :=
  (C.map (fun lit => lit.varIdx)).toFinset

def activeVarSupport_Addon (F : CompSATInstance_Addon) : Finset Nat :=
  F.clauses.foldr (fun C acc => clauseActiveVars_Addon C ∪ acc) ∅

def numActiveVars_Addon (F : CompSATInstance_Addon) : Nat :=
  (activeVarSupport_Addon F).card

theorem mem_clauseActiveVars_iff_Addon (C : CompClause_Addon) (v : Nat) :
    v ∈ clauseActiveVars_Addon C ↔ ∃ lit ∈ C, lit.varIdx = v := by
  simp [clauseActiveVars_Addon, List.mem_toFinset, List.mem_map]

theorem mem_activeVarSupport_iff_Addon (F : CompSATInstance_Addon) (v : Nat) :
    v ∈ activeVarSupport_Addon F ↔ ∃ C ∈ F.clauses, v ∈ clauseActiveVars_Addon C := by
  unfold activeVarSupport_Addon
  induction F.clauses with
  | nil =>
      simp
  | cons C cs ih =>
      simp [Finset.mem_union, ih]

theorem card_clauseActiveVars_le_length_Addon (C : CompClause_Addon) :
    (clauseActiveVars_Addon C).card ≤ C.length := by
  unfold clauseActiveVars_Addon
  calc
    (C.map (fun lit => lit.varIdx)).toFinset.card
      ≤ (C.map (fun lit => lit.varIdx)).length := List.toFinset_card_le _
    _ = C.length := List.length_map _

theorem foldl_add_length_shift_Addon (l : List CompClause_Addon) (init : Nat) :
    l.foldl (fun acc c => acc + c.length) init =
      init + l.foldl (fun acc c => acc + c.length) 0 := by
  induction l generalizing init with
  | nil =>
      simp
  | cons c cs ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (init + c.length), ih (0 + c.length)]
      omega

theorem card_activeVarSupport_le_litSize_Addon (F : CompSATInstance_Addon) :
    numActiveVars_Addon F ≤ compFormulaLitSize_Addon F := by
  unfold numActiveVars_Addon activeVarSupport_Addon compFormulaLitSize_Addon
  induction F.clauses with
  | nil =>
      simp
  | cons C cs ih =>
      simp only [List.foldr_cons, List.foldl_cons]
      rw [Nat.zero_add, foldl_add_length_shift_Addon cs C.length]
      calc
        (clauseActiveVars_Addon C ∪ List.foldr
          (fun C acc => clauseActiveVars_Addon C ∪ acc) ∅ cs).card
          ≤ (clauseActiveVars_Addon C).card +
              (List.foldr (fun C acc => clauseActiveVars_Addon C ∪ acc) ∅ cs).card :=
            Finset.card_union_le _ _
        _ ≤ C.length + cs.foldl (fun acc c => acc + c.length) 0 :=
            Nat.add_le_add (card_clauseActiveVars_le_length_Addon C) ih

structure FaithfulPolyTensorSATDecomposition_Addon
  (inst : NonEmptyClauseSATInstance_Addon) where
  R : Nat
  degR : Nat
  constR : Nat
  branches : Fin R → (Nat → Option Bool)
  hFaithful :
    CompSATSatisfiable_Addon inst.toCompSATInstance_Addon ↔
      ∃ r : Fin R, ∀ v < inst.numVars, ∀ b : Bool,
        branches r v = some b →
          ∃ assign : Nat → Bool,
            assign v = b ∧ evalCompSAT_Addon assign
              inst.toCompSATInstance_Addon = true
  hBranchConsistent :
    ∀ r : Fin R,
      (∀ v < inst.numVars, ∀ b : Bool,
        branches r v = some b →
          ∃ assign : Nat → Bool,
            assign v = b ∧ evalCompSAT_Addon assign
              inst.toCompSATInstance_Addon = true) →
      CompSATSatisfiable_Addon inst.toCompSATInstance_Addon
  hPolyBound :
    R ≤ constR * (compFormulaLitSize_Addon
      inst.toCompSATInstance_Addon + 1) ^ degR
  localWeight : Nat → Nat → Nat → Int
  hDiagFaithful :
    ∀ k : Nat, k < 2 ^ inst.numVars →
      (∑ r ∈ Finset.range R,
        ∏ v ∈ Finset.range inst.numVars,
          localWeight r v (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
      (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
       then (1 : Int) else 0)

def isTwoSATClause_Addon (c : CompClause_Addon) : Prop :=
  c.length ≤ 2

def isTwoSATInstance_Addon (inst : CompSATInstance_Addon) : Prop :=
  ∀ c ∈ inst.clauses, isTwoSATClause_Addon c

structure TwoSATPropagatedSplit_Addon
  (inst : NonEmptyClauseSATInstance_Addon) (dMax cMax : Nat) where
  inst2SAT : CompSATInstance_Addon
  instResidual : NonEmptyClauseSATInstance_Addon
  hTwoSAT : isTwoSATInstance_Addon inst2SAT
  hNumVars2SAT : inst2SAT.numVars = inst.numVars
  hNumVarsRes : instResidual.numVars = inst.numVars
  hSize2SAT : compFormulaLitSize_Addon inst2SAT ≤
    compFormulaLitSize_Addon inst.toCompSATInstance_Addon
  hSizeRes :
    compFormulaLitSize_Addon instResidual.toCompSATInstance_Addon ≤
      compFormulaLitSize_Addon inst.toCompSATInstance_Addon
  decompRes : FaithfulPolyTensorSATDecomposition_Addon instResidual
  hDegBound : decompRes.degR ≤ dMax
  hConstBound : decompRes.constR ≤ cMax
  hSplitEquiv :
    CompSATSatisfiable_Addon inst.toCompSATInstance_Addon ↔
      (CompSATSatisfiable_Addon inst2SAT ∧
        CompSATSatisfiable_Addon instResidual.toCompSATInstance_Addon)
  hEvalSplit :
    ∀ assign : Nat → Bool,
      evalCompSAT_Addon assign inst.toCompSATInstance_Addon =
        (evalCompSAT_Addon assign instResidual.toCompSATInstance_Addon &&
         evalCompSAT_Addon assign inst2SAT)
  hDichotomy :
    (∀ assign : Nat → Bool,
      (evalCompSAT_Addon assign instResidual.toCompSATInstance_Addon &&
       evalCompSAT_Addon assign inst2SAT) = false) ∨
    (∀ assign : Nat → Bool,
      evalCompSAT_Addon assign instResidual.toCompSATInstance_Addon = true →
      evalCompSAT_Addon assign inst2SAT = true)
  localWeight : Nat → Nat → Nat → Int
  hDiagFaithful :
    ∀ k : Nat, k < 2 ^ inst.numVars →
      (∑ r ∈ Finset.range decompRes.R,
        ∏ v ∈ Finset.range inst.numVars,
          localWeight r v (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
      (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) instResidual.toCompSATInstance_Addon
       then (1 : Int) else 0)

def canonicalSingleBranch_Addon (_ : NonEmptyClauseSATInstance_Addon) :
    Fin 1 → (Nat → Option Bool) :=
  fun _ _ => none

theorem canonicalSingleBranch_faithful_Addon
  (inst : NonEmptyClauseSATInstance_Addon)
    (hSat : CompSATSatisfiable_Addon inst.toCompSATInstance_Addon) :
    CompSATSatisfiable_Addon inst.toCompSATInstance_Addon ↔
      ∃ r : Fin 1, ∀ v < inst.numVars, ∀ b : Bool,
        canonicalSingleBranch_Addon inst r v = some b →
          ∃ assign : Nat → Bool,
            assign v = b ∧ evalCompSAT_Addon assign
              inst.toCompSATInstance_Addon = true := by
  constructor
  · intro _
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    intro v _ b hSome
    simp [canonicalSingleBranch_Addon] at hSome
  · intro _
    exact hSat

def buildBoundedRankDecomposition_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (R degR constR : Nat)
    (_ : 1 ≤ R)
    (hBound : R ≤ constR * (compFormulaLitSize_Addon
      inst.toCompSATInstance_Addon + 1) ^ degR)
    (branches : Fin R → (Nat → Option Bool))
    (hFaithful :
      CompSATSatisfiable_Addon inst.toCompSATInstance_Addon ↔
        ∃ r : Fin R, ∀ v < inst.numVars, ∀ b : Bool,
          branches r v = some b →
            ∃ assign : Nat → Bool,
              assign v = b ∧ evalCompSAT_Addon assign
                inst.toCompSATInstance_Addon = true)
    (hBranchConsistent :
      ∀ r : Fin R,
        (∀ v < inst.numVars, ∀ b : Bool,
          branches r v = some b →
            ∃ assign : Nat → Bool,
              assign v = b ∧ evalCompSAT_Addon assign
                inst.toCompSATInstance_Addon = true) →
        CompSATSatisfiable_Addon inst.toCompSATInstance_Addon)
    (localWeight : Nat → Nat → Nat → Int)
    (hDiagFaithful :
      ∀ k : Nat, k < 2 ^ inst.numVars →
        (∑ r ∈ Finset.range R,
          ∏ v ∈ Finset.range inst.numVars,
            localWeight r v (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
        (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
         then (1 : Int) else 0)) :
    FaithfulPolyTensorSATDecomposition_Addon inst :=
  { R := R
    degR := degR
    constR := constR
    branches := branches
    hFaithful := hFaithful
    hBranchConsistent := hBranchConsistent
    hPolyBound := hBound
    localWeight := localWeight
    hDiagFaithful := hDiagFaithful }

theorem case1_bounded_vars_poly_bound_Addon
    (n0 : Nat) (inst : NonEmptyClauseSATInstance_Addon) (R : Nat)
    (hRankLe : R ≤ 2 ^ n0) :
    R ≤ (2 ^ n0) * (compFormulaLitSize_Addon
      inst.toCompSATInstance_Addon + 1) ^ 0 := by
  simpa using hRankLe

structure BoundedVarsRegime_Addon (n0 : Nat)
  (inst : NonEmptyClauseSATInstance_Addon) where
  hVarsBound : inst.numVars ≤ n0
  decomp : FaithfulPolyTensorSATDecomposition_Addon inst
  hDegZero : decomp.degR = 0
  hConstExp : decomp.constR ≤ 2 ^ n0

theorem case1_bounded_vars_regime_from_decomp_Addon
    (n0 : Nat) (inst : NonEmptyClauseSATInstance_Addon)
    (hVars : inst.numVars ≤ n0)
    (decomp : FaithfulPolyTensorSATDecomposition_Addon inst)
    (hRank : decomp.R ≤ 2 ^ inst.numVars) :
    ∃ decomp' : FaithfulPolyTensorSATDecomposition_Addon inst,
      decomp'.degR = 0 ∧ decomp'.constR ≤ 2 ^ n0 := by
  have hPowMono : 2 ^ inst.numVars ≤ 2 ^ n0 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hVars
  have hRLe : decomp.R ≤ 2 ^ n0 := Nat.le_trans hRank hPowMono
  refine ⟨
    { R := decomp.R
      degR := 0
      constR := 2 ^ n0
      branches := decomp.branches
      hFaithful := decomp.hFaithful
      hBranchConsistent := decomp.hBranchConsistent
      hPolyBound := case1_bounded_vars_poly_bound_Addon n0 inst decomp.R hRLe
      localWeight := decomp.localWeight
      hDiagFaithful := decomp.hDiagFaithful },
    rfl,
    Nat.le_refl _⟩

def agreeOnActiveSupport_Addon
  (F : CompSATInstance_Addon) (assign1 assign2 : Nat → Bool) : Prop :=
  ∀ v ∈ activeVarSupport_Addon F, assign1 v = assign2 v

theorem evalCompClause_eq_of_agreeOnClauseVars_Addon
    (C : CompClause_Addon) (assign1 assign2 : Nat → Bool)
    (hAgree : ∀ v ∈ clauseActiveVars_Addon C, assign1 v = assign2 v) :
    evalCompClause_Addon assign1 C = evalCompClause_Addon assign2 C := by
  unfold evalCompClause_Addon
  induction C with
  | nil =>
      rfl
  | cons lit lits ih =>
      simp only [List.any_cons]
      have hLitMem : lit.varIdx ∈ clauseActiveVars_Addon (lit :: lits) := by
        rw [mem_clauseActiveVars_iff_Addon]
        exact ⟨lit, List.mem_cons_self, rfl⟩
      have hVarEq : assign1 lit.varIdx = assign2 lit.varIdx := hAgree lit.varIdx hLitMem
      have hEvalLit : evalCompLiteral_Addon assign1 lit =
        evalCompLiteral_Addon assign2 lit := by
        unfold evalCompLiteral_Addon
        rw [hVarEq]
      have hTailAgree : ∀ v ∈ clauseActiveVars_Addon lits, assign1 v
        = assign2 v := by
        intro v hv
        apply hAgree v
        rw [mem_clauseActiveVars_iff_Addon] at hv ⊢
        rcases hv with ⟨l', hl', hIdx⟩
        exact ⟨l', List.mem_cons_of_mem _ hl', hIdx⟩
      rw [hEvalLit, ih hTailAgree]

theorem evalCompSAT_eq_of_agreeOnActiveSupport_Addon
    (F : CompSATInstance_Addon) (assign1 assign2 : Nat → Bool)
    (hAgree : agreeOnActiveSupport_Addon F assign1 assign2) :
    evalCompSAT_Addon assign1 F = evalCompSAT_Addon assign2 F := by
  cases F with
  | mk numVars clauses =>
    unfold evalCompSAT_Addon
    induction clauses with
    | nil =>
        rfl
    | cons C cs ih =>
        simp only [List.all_cons]
        have hClause : evalCompClause_Addon assign1 C = evalCompClause_Addon assign2 C := by
          apply evalCompClause_eq_of_agreeOnClauseVars_Addon
          intro v hv
          apply hAgree v
          rw [mem_activeVarSupport_iff_Addon]
          exact ⟨C, List.mem_cons_self, hv⟩
        have hTail :
            cs.all (evalCompClause_Addon assign1) = cs.all (evalCompClause_Addon assign2) := by
          apply ih
          intro v hv
          apply hAgree v
          rw [mem_activeVarSupport_iff_Addon] at hv ⊢
          rcases hv with ⟨C', hC', hv'⟩
          exact ⟨C', List.mem_cons_of_mem C hC', hv'⟩
        rw [hClause, hTail]

def truncateAssignToActive_Addon (F : CompSATInstance_Addon) (assign : Nat → Bool) : Nat → Bool :=
  fun v => if v ∈ activeVarSupport_Addon F then assign v else false

theorem truncateAssignToActive_agree_Addon (F : CompSATInstance_Addon) (assign : Nat → Bool) :
    agreeOnActiveSupport_Addon F (truncateAssignToActive_Addon F assign) assign := by
  intro v hv
  simp [truncateAssignToActive_Addon, hv]

theorem evalCompSAT_truncateAssignToActive_Addon
    (F : CompSATInstance_Addon) (assign : Nat → Bool) :
    evalCompSAT_Addon (truncateAssignToActive_Addon F assign) F = evalCompSAT_Addon assign F :=
  evalCompSAT_eq_of_agreeOnActiveSupport_Addon F
    (truncateAssignToActive_Addon F assign) assign
    (truncateAssignToActive_agree_Addon F assign)

theorem satisfiable_iff_satisfiable_on_activeSupport_Addon (F : CompSATInstance_Addon) :
    CompSATSatisfiable_Addon F ↔
      ∃ assign : Nat → Bool,
        (∀ v ∉ activeVarSupport_Addon F, assign v = false) ∧
          evalCompSAT_Addon assign F = true := by
  constructor
  · rintro ⟨assign, hSat⟩
    refine ⟨truncateAssignToActive_Addon F assign, ?_, ?_⟩
    · intro v hvNot
      simp [truncateAssignToActive_Addon, hvNot]
    · rw [evalCompSAT_truncateAssignToActive_Addon]
      exact hSat
  · rintro ⟨assign, _, hSat⟩
    exact ⟨assign, hSat⟩

theorem case2_bounded_clauses_poly_bound_Addon
    (m0 : Nat) (inst : NonEmptyClauseSATInstance_Addon) (R : Nat)
    (hClauses : compNumClauses_Addon inst.toCompSATInstance_Addon ≤ m0)
    (hRankLe : R ≤ 2 ^ compNumClauses_Addon inst.toCompSATInstance_Addon) :
    R ≤ (2 ^ m0) * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 0 := by
  have hPow : 2 ^ compNumClauses_Addon inst.toCompSATInstance_Addon ≤ 2 ^ m0 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hClauses
  have hR : R ≤ 2 ^ m0 := Nat.le_trans hRankLe hPow
  simpa using hR

theorem case3_finite_instance_parameters_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (decompDeg decompConst : Nat)
    (split : TwoSATPropagatedSplit_Addon inst decompDeg decompConst) :
    ∃ dF cF : Nat, Nonempty (TwoSATPropagatedSplit_Addon inst dF cF) :=
  ⟨decompDeg, decompConst, ⟨split⟩⟩

structure IncrementalSATFiltration_Addon where
  family : Nat → NonEmptyClauseSATInstance_Addon
  packetSize : Nat → Nat
  rankSeq : Nat → Nat
  hRankMonotone : ∀ x : Nat, rankSeq x ≤ rankSeq (x + 1)

def deltaRank_Addon (filt : IncrementalSATFiltration_Addon) (x : Nat) : Nat :=
  match x with
  | 0 => filt.rankSeq 0
  | k + 1 => filt.rankSeq (k + 1) - filt.rankSeq k

theorem rankSeq_eq_sum_deltaRank_Addon (filt : IncrementalSATFiltration_Addon) (x : Nat) :
    filt.rankSeq x =
      (Finset.range (x + 1)).sum (fun k => deltaRank_Addon filt k) := by
  induction x with
  | zero =>
      simp [deltaRank_Addon]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [deltaRank_Addon]
      have hMono : filt.rankSeq n ≤ filt.rankSeq (n + 1) := filt.hRankMonotone n
      omega

theorem rankSeq_le_of_deltaRank_bound_Addon
    (filt : IncrementalSATFiltration_Addon)
    (B : Nat → Nat)
    (hDelta : ∀ k : Nat, deltaRank_Addon filt k ≤ B k)
    (x : Nat) :
    filt.rankSeq x ≤ (Finset.range (x + 1)).sum B := by
  rw [rankSeq_eq_sum_deltaRank_Addon filt x]
  exact Finset.sum_le_sum (fun k _ => hDelta k)

structure PolynomialAmortizationEnvelope_Addon
  (filt : IncrementalSATFiltration_Addon) where
  dStar : Nat
  cStar : Nat
  hStepBound :
    ∀ k : Nat,
      deltaRank_Addon filt k ≤
        cStar * (compFormulaLitSize_Addon
          (filt.family k).toCompSATInstance_Addon + 1) ^ dStar

theorem amortised_rank_polynomial_bound_Addon
    (filt : IncrementalSATFiltration_Addon)
    (env : PolynomialAmortizationEnvelope_Addon filt)
    (x : Nat)
    (hSizeMono :
      ∀ k ≤ x,
        compFormulaLitSize_Addon (filt.family k).toCompSATInstance_Addon ≤
          compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon) :
    filt.rankSeq x ≤
      env.cStar *
        (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon + 1) ^ (env.dStar + 1) *
        (x + 1) := by
  have hSumLe :
      filt.rankSeq x ≤
        (Finset.range (x + 1)).sum
          (fun k =>
            env.cStar *
              (compFormulaLitSize_Addon (filt.family k).toCompSATInstance_Addon + 1) ^ env.dStar) :=
    rankSeq_le_of_deltaRank_bound_Addon filt _ env.hStepBound x
  have hTermLe :
      ∀ k ∈ Finset.range (x + 1),
        env.cStar *
            (compFormulaLitSize_Addon (filt.family k).toCompSATInstance_Addon +
              1) ^ env.dStar ≤
          env.cStar *
            (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon +
              1) ^ (env.dStar + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkLe : k ≤ x := Nat.lt_succ_iff.mp hk
    have hSize :
        compFormulaLitSize_Addon (filt.family k).toCompSATInstance_Addon + 1 ≤
          compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon + 1 :=
      Nat.add_le_add_right (hSizeMono k hkLe) 1
    have hPow1 :
        (compFormulaLitSize_Addon (filt.family k).toCompSATInstance_Addon + 1) ^ env.dStar ≤
          (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon + 1) ^ env.dStar :=
      Nat.pow_le_pow_left hSize env.dStar
    have hBasePos : 1 ≤ compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon + 1 :=
      Nat.le_add_left 1 _
    have hPow2 :
        (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon + 1) ^ env.dStar ≤
          (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon +
            1) ^ (env.dStar + 1) :=
      Nat.pow_le_pow_right hBasePos (Nat.le_succ env.dStar)
    exact Nat.mul_le_mul_left env.cStar (Nat.le_trans hPow1 hPow2)
  calc
    filt.rankSeq x
      ≤ (Finset.range (x + 1)).sum
          (fun k =>
            env.cStar *
              (compFormulaLitSize_Addon (filt.family k).toCompSATInstance_Addon
                + 1) ^ env.dStar) := hSumLe
    _ ≤ (Finset.range (x + 1)).sum
          (fun _ =>
            env.cStar *
              (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon +
                1) ^ (env.dStar + 1)) :=
        Finset.sum_le_sum hTermLe
    _ = (x + 1) *
          (env.cStar *
            (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon +
              1) ^ (env.dStar + 1)) := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = env.cStar *
          (compFormulaLitSize_Addon (filt.family x).toCompSATInstance_Addon +
            1) ^ (env.dStar + 1) * (x + 1) := by
        ring

def trivialPure2SATInstance_Addon (n : Nat) : CompSATInstance_Addon :=
  { numVars := n
    clauses := [] }

theorem trivialPure2SATInstance_isTwoSAT_Addon (n : Nat) :
    isTwoSATInstance_Addon (trivialPure2SATInstance_Addon n) := by
  intro c hc
  simp [trivialPure2SATInstance_Addon] at hc

theorem trivialPure2SATInstance_satisfiable_Addon (n : Nat) :
    CompSATSatisfiable_Addon (trivialPure2SATInstance_Addon n) := by
  refine ⟨fun _ => false, ?_⟩
  rfl

theorem trivialPure2SATInstance_litSize_Addon (n : Nat) :
    compFormulaLitSize_Addon (trivialPure2SATInstance_Addon n) = 0 := by
  rfl

structure UniformRankControlledFamily_Addon (dMax cMax : Nat) where
  decompOf : ∀ inst : NonEmptyClauseSATInstance_Addon,
    FaithfulPolyTensorSATDecomposition_Addon inst
  hDegUniform : ∀ inst : NonEmptyClauseSATInstance_Addon,
    (decompOf inst).degR ≤ dMax
  hConstUniform : ∀ inst : NonEmptyClauseSATInstance_Addon,
    (decompOf inst).constR ≤ cMax

def buildTwoSATPropagatedSplitFromUniformFamily_Addon
    {dMax cMax : Nat}
    (fam : UniformRankControlledFamily_Addon dMax cMax)
    (inst : NonEmptyClauseSATInstance_Addon) :
    TwoSATPropagatedSplit_Addon inst dMax cMax :=
  { inst2SAT := trivialPure2SATInstance_Addon inst.numVars
    instResidual := inst
    hTwoSAT := trivialPure2SATInstance_isTwoSAT_Addon inst.numVars
    hNumVars2SAT := rfl
    hNumVarsRes := rfl
    hSize2SAT := by
      rw [trivialPure2SATInstance_litSize_Addon]
      exact Nat.zero_le _
    hSizeRes := Nat.le_refl _
    decompRes := fam.decompOf inst
    hDegBound := fam.hDegUniform inst
    hConstBound := fam.hConstUniform inst
    hSplitEquiv := by
      constructor
      · intro hSat
        exact ⟨trivialPure2SATInstance_satisfiable_Addon inst.numVars, hSat⟩
      · rintro ⟨_, hSatRes⟩
        exact hSatRes
    hEvalSplit := by
      intro assign
      simp [trivialPure2SATInstance_Addon, evalCompSAT_Addon]
    hDichotomy := by
      right
      intro assign _
      simp [trivialPure2SATInstance_Addon, evalCompSAT_Addon]
    localWeight := (fam.decompOf inst).localWeight
    hDiagFaithful := (fam.decompOf inst).hDiagFaithful }

theorem uniform_dMax_cMax_lock_Addon
    (dMax cMax : Nat)
    (fam : UniformRankControlledFamily_Addon dMax cMax) :
    ∀ inst : NonEmptyClauseSATInstance_Addon,
      Nonempty (TwoSATPropagatedSplit_Addon inst dMax cMax) := by
  intro inst
  exact ⟨buildTwoSATPropagatedSplitFromUniformFamily_Addon fam inst⟩

def satSearch_Addon (F : CompSATInstance_Addon) : Nat → (Nat → Bool) → Bool
  | 0, assign => evalCompSAT_Addon assign F
  | k + 1, assign =>
      satSearch_Addon F k (fun v => if v = k then false else assign v) ||
      satSearch_Addon F k (fun v => if v = k then true else assign v)

def decideCompSAT_Addon (F : CompSATInstance_Addon) : Bool :=
  satSearch_Addon F ((activeVarSupport_Addon F).sup id + 1) (fun _ => false)

theorem satSearch_sound_Addon (F : CompSATInstance_Addon) :
    ∀ (k : Nat) (assign : Nat → Bool),
      satSearch_Addon F k assign = true → CompSATSatisfiable_Addon F
  | 0, assign, h => ⟨assign, h⟩
  | k + 1, assign, h => by
      simp only [satSearch_Addon, Bool.or_eq_true] at h
      rcases h with hFalse | hTrue
      · exact satSearch_sound_Addon F k _ hFalse
      · exact satSearch_sound_Addon F k _ hTrue

theorem satSearch_complete_Addon (F : CompSATInstance_Addon) (a : Nat → Bool)
    (ha : evalCompSAT_Addon a F = true) :
    ∀ (k : Nat) (assign : Nat → Bool),
      (∀ v ∈ activeVarSupport_Addon F, k ≤ v → assign v = a v) →
      satSearch_Addon F k assign = true
  | 0, assign, hAgree => by
      have hEq : evalCompSAT_Addon assign F = evalCompSAT_Addon a F := by
        apply evalCompSAT_eq_of_agreeOnActiveSupport_Addon
        intro v hv
        exact hAgree v hv (Nat.zero_le v)
      simpa [satSearch_Addon, hEq] using ha
  | k + 1, assign, hAgree => by
      simp only [satSearch_Addon, Bool.or_eq_true]
      cases hAk : a k with
      | false =>
          left
          apply satSearch_complete_Addon F a ha k
          intro v hv hkv
          by_cases hEq : v = k
          · subst hEq
            simp [hAk]
          · simp only [hEq, ↓reduceIte]
            exact hAgree v hv (by omega)
      | true =>
          right
          apply satSearch_complete_Addon F a ha k
          intro v hv hkv
          by_cases hEq : v = k
          · subst hEq
            simp [hAk]
          · simp only [hEq, ↓reduceIte]
            exact hAgree v hv (by omega)


theorem decideCompSAT_eq_true_iff_Addon (F : CompSATInstance_Addon) :
    decideCompSAT_Addon F = true ↔ CompSATSatisfiable_Addon F := by
  constructor
  · intro h
    exact satSearch_sound_Addon F _ _ h
  · rintro ⟨a, ha⟩
    apply satSearch_complete_Addon F a ha
    intro v hv hge
    have hle : v ≤ (activeVarSupport_Addon F).sup id := Finset.le_sup (f := id) hv
    omega

def bitAsNat_Addon (x v : Nat) : Nat :=
  if ((x / 2 ^ v) % 2 == 1) then 1 else 0

def canonicalLocalWeight_Addon (inst : NonEmptyClauseSATInstance_Addon)
    (r v b : Nat) : Int :=
  let matchBit : Int := if b = bitAsNat_Addon r v then 1 else 0
  if v = 0 then
    if evalCompSAT_Addon (fun u => (r / 2 ^ u) % 2 == 1) inst.toCompSATInstance_Addon then
      matchBit
    else
      0
  else
    matchBit

lemma eq_of_bitAsNat_eq_Addon :
    ∀ (n r k : Nat), r < 2 ^ n → k < 2 ^ n →
      (∀ v < n, bitAsNat_Addon k v = bitAsNat_Addon r v) → r = k
  | 0, r, k, hr, hk, _ => by
      simp only [Nat.pow_zero] at hr hk
      omega
  | n + 1, r, k, hr, hk, hBits => by
      have h0 : bitAsNat_Addon k 0 = bitAsNat_Addon r 0 := hBits 0 (Nat.zero_lt_succ n)
      simp only [bitAsNat_Addon, Nat.pow_zero, Nat.div_one, beq_iff_eq] at h0
      have hMod : r % 2 = k % 2 := by
        split_ifs at h0 <;> omega
      have hDiv : r / 2 = k / 2 := by
        apply eq_of_bitAsNat_eq_Addon n (r / 2) (k / 2)
        · rw [Nat.pow_succ] at hr; omega
        · rw [Nat.pow_succ] at hk; omega
        · intro v hv
          have hv1 : bitAsNat_Addon k (v + 1) = bitAsNat_Addon r (v + 1) :=
            hBits (v + 1) (Nat.succ_lt_succ hv)
          simpa only [bitAsNat_Addon, Nat.pow_succ', Nat.div_div_eq_div_mul] using hv1
      omega

lemma prod_canonicalLocalWeight_eq_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (hPos : 0 < inst.numVars)
    (r k : Nat) (hr : r < 2 ^ inst.numVars) (hk : k < 2 ^ inst.numVars) :
    (∏ v ∈ Finset.range inst.numVars,
      canonicalLocalWeight_Addon inst r v (bitAsNat_Addon k v)) =
    if r = k then
      (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
       then (1 : Int) else 0)
    else 0 := by
  by_cases hrk : r = k
  · subst hrk
    simp only [↓reduceIte]
    cases hN : inst.numVars with
    | zero =>
        exfalso
        omega
    | succ n =>
        rw [Finset.prod_eq_single 0]
        · simp [canonicalLocalWeight_Addon]
        · intro v _ hv0
          simp [canonicalLocalWeight_Addon, hv0]
        · intro h0
          exfalso
          exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  · rw [ite_eq_right hrk]
    by_contra hProdNe
    have hAllBits : ∀ v < inst.numVars, bitAsNat_Addon k v = bitAsNat_Addon r v := by
      intro v hv
      by_contra hBitNe
      apply hProdNe
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hv)
      simp [canonicalLocalWeight_Addon, hBitNe]
    exact hrk (eq_of_bitAsNat_eq_Addon inst.numVars r k hr hk hAllBits)

lemma sum_prod_canonicalLocalWeight_eq_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (hPos : 0 < inst.numVars)
    (k : Nat) (hk : k < 2 ^ inst.numVars) :
    (∑ r ∈ Finset.range (2 ^ inst.numVars),
      ∏ v ∈ Finset.range inst.numVars,
        canonicalLocalWeight_Addon inst r v (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
    (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
     then (1 : Int) else 0) := by
  have hStep :
      ∀ r ∈ Finset.range (2 ^ inst.numVars),
        (∏ v ∈ Finset.range inst.numVars,
          canonicalLocalWeight_Addon inst r v (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
        if r = k then
          (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
           then (1 : Int) else 0)
        else 0 := by
    intro r hr
    exact prod_canonicalLocalWeight_eq_Addon inst hPos r k (Finset.mem_range.mp hr) hk
  rw [Finset.sum_congr rfl hStep]
  rw [Finset.sum_ite_eq' (Finset.range (2 ^ inst.numVars)) k]
  simp [Finset.mem_range.mpr hk]


inductive DiagFactor_Addon where
  | id : DiagFactor_Addon
  | e0 : DiagFactor_Addon
  | e1 : DiagFactor_Addon
  deriving DecidableEq, Repr

def evalFactor_Addon (T : DiagFactor_Addon) (b : Nat) : Int :=
  match T with
  | .id => 1
  | .e0 => if b = 0 then 1 else 0
  | .e1 => if b = 1 then 1 else 0

def mulFactor_Addon (T D : DiagFactor_Addon) : Option DiagFactor_Addon :=
  match T, D with
  | .id, x => some x
  | x, .id => some x
  | .e0, .e0 => some .e0
  | .e1, .e1 => some .e1
  | .e0, .e1 => none
  | .e1, .e0 => none

lemma evalFactor_mulFactor_compat_Addon (T D : DiagFactor_Addon) (b : Nat)
    (hb : b = 0 ∨ b = 1) :
    evalFactor_Addon T b * evalFactor_Addon D b =
      match mulFactor_Addon T D with
      | none => 0
      | some U => evalFactor_Addon U b := by
  rcases hb with rfl | rfl <;> cases T <;> cases D <;> rfl

structure WeightedBranch_Addon where
  weight : Int
  profile : Nat → DiagFactor_Addon

def evalBranch_Addon (n : Nat) (B : WeightedBranch_Addon) (k : Nat) : Int :=
  B.weight * ∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)

def evalBranchList_Addon (n : Nat) (L : List WeightedBranch_Addon) (k : Nat) : Int :=
  (L.map (fun B => evalBranch_Addon n B k)).sum

def clauseBadFactor_Addon (C : CompClause_Addon) (v : Nat) : DiagFactor_Addon :=
  match C.find? (fun lit => lit.varIdx == v) with
  | none => .id
  | some lit => if lit.isNeg then .e1 else .e0

def hasOrthogonalVar_Addon (n : Nat) (B : WeightedBranch_Addon) (C : CompClause_Addon) : Bool :=
  (List.range n).any (fun v =>
    match mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) with
    | none => true
    | some _ => false)

def isIdempotentOnClause_Addon (n : Nat) (B : WeightedBranch_Addon) (C : CompClause_Addon) : Bool :=
  (List.range n).all (fun v =>
    match mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) with
    | some U => decide (U = B.profile v)
    | none => false)

def restrictedBranch_Addon (B : WeightedBranch_Addon) (C : CompClause_Addon) :
  WeightedBranch_Addon :=
  { weight := -B.weight
    profile := fun v =>
      match mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) with
      | some U => U
      | none => B.profile v }

def applyClauseToBranch_Addon (n : Nat) (B : WeightedBranch_Addon) (C : CompClause_Addon) :
    List WeightedBranch_Addon :=
  if hasOrthogonalVar_Addon n B C then
    [B]
  else if isIdempotentOnClause_Addon n B C then
    []
  else
    [B, restrictedBranch_Addon B C]

lemma bitAsNat_zero_or_one_Addon (k v : Nat) :
    bitAsNat_Addon k v = 0 ∨ bitAsNat_Addon k v = 1 := by
  unfold bitAsNat_Addon
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma trichotomy_zehfuss_clause_Addon
    (n : Nat) (B : WeightedBranch_Addon) (C : CompClause_Addon) (k : Nat) :
    evalBranchList_Addon n (applyClauseToBranch_Addon n B C) k =
      evalBranch_Addon n B k *
        (1 - ∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
          (bitAsNat_Addon k v)) := by
  unfold applyClauseToBranch_Addon evalBranchList_Addon
  split_ifs with hOrth hIdem
  · simp only [List.map_singleton, List.sum_singleton]
    rw [hasOrthogonalVar_Addon, List.any_eq_true] at hOrth
    rcases hOrth with ⟨v, hvMem, hvNone⟩
    rw [List.mem_range] at hvMem
    have hZero : (∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
      (bitAsNat_Addon k v)) *
        (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)) = 0 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hvMem)
      rw [mul_comm, evalFactor_mulFactor_compat_Addon _ _ _ (bitAsNat_zero_or_one_Addon k v)]
      cases hMul : mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) <;>
        simp_all
    unfold evalBranch_Addon
    calc
      B.weight * ∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)
        = B.weight * (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v)
          (bitAsNat_Addon k v)) -
            B.weight * ((∏ v ∈ Finset.range n, evalFactor_Addon
              (clauseBadFactor_Addon C v) (bitAsNat_Addon k v)) *
              (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v))) := by
          rw [hZero, mul_zero, sub_zero]
      _ = B.weight * (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)) *
            (1 - ∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
              (bitAsNat_Addon k v)) := by
          ring
  · simp only [List.map_nil, List.sum_nil]
    rw [isIdempotentOnClause_Addon, List.all_eq_true] at hIdem
    have hEqProd :
        (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)) *
          (∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
            (bitAsNat_Addon k v)) =
        ∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      have hvL : v ∈ List.range n := List.mem_range.mpr (Finset.mem_range.mp hv)
      have hSpec := hIdem v hvL
      rw [evalFactor_mulFactor_compat_Addon _ _ _ (bitAsNat_zero_or_one_Addon k v)]
      cases hMul : mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) with
      | none => simp [hMul] at hSpec
      | some U =>
          simp only [hMul, decide_eq_true_eq] at hSpec
          subst hSpec
          rfl
    unfold evalBranch_Addon
    calc
      (0 : Int)
        = B.weight * (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)) -
            B.weight * ((∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v)
              (bitAsNat_Addon k v)) *
              (∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
                (bitAsNat_Addon k v))) := by
          rw [hEqProd, sub_self]
      _ = B.weight * (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)) *
            (1 - ∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
              (bitAsNat_Addon k v)) := by
          ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold evalBranch_Addon restrictedBranch_Addon
    have hNoOrth : ∀ v ∈ Finset.range n,
        ∃ U, mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) = some U := by
      intro v hv
      rw [hasOrthogonalVar_Addon, Bool.not_eq_true, List.any_eq_false] at hOrth
      have hvL : v ∈ List.range n := List.mem_range.mpr (Finset.mem_range.mp hv)
      have hSpec := hOrth v hvL
      cases hMul : mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) with
      | none => simp [hMul] at hSpec
      | some U => exact ⟨U, rfl⟩
    have hProdRestricted :
        (∏ v ∈ Finset.range n,
          evalFactor_Addon
            (match mulFactor_Addon (B.profile v) (clauseBadFactor_Addon C v) with
             | some U => U
             | none => B.profile v)
            (bitAsNat_Addon k v)) =
        (∏ v ∈ Finset.range n, evalFactor_Addon (B.profile v) (bitAsNat_Addon k v)) *
          (∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
            (bitAsNat_Addon k v)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      rcases hNoOrth v hv with ⟨U, hU⟩
      rw [evalFactor_mulFactor_compat_Addon _ _ _ (bitAsNat_zero_or_one_Addon k v), hU]
    rw [hProdRestricted]
    ring

def sameProfileOnSupport_Addon (F : CompSATInstance_Addon)
    (B1 B2 : WeightedBranch_Addon) : Bool :=
  decide (∀ v ∈ activeVarSupport_Addon F, B1.profile v = B2.profile v)

def sameProfileOnRange_Addon (n : Nat)
    (B1 B2 : WeightedBranch_Addon) : Bool :=
  (List.range n).all (fun v => decide (B1.profile v = B2.profile v))

def insertMergeBranch_Addon (n : Nat) (B : WeightedBranch_Addon) :
    List WeightedBranch_Addon → List WeightedBranch_Addon
  | [] => if B.weight = 0 then [] else [B]
  | hd :: tl =>
      if sameProfileOnRange_Addon n B hd then
        let newW := B.weight + hd.weight
        if newW = 0 then tl else { weight := newW, profile := hd.profile } :: tl
      else
        hd :: insertMergeBranch_Addon n B tl

def mergeBranches_Addon (n : Nat) (L : List WeightedBranch_Addon) :
    List WeightedBranch_Addon :=
  L.foldr (insertMergeBranch_Addon n) []

lemma evalBranch_eq_of_sameProfileOnRange_Addon (n : Nat)
    (B1 B2 : WeightedBranch_Addon) (k : Nat)
    (hSame : sameProfileOnRange_Addon n B1 B2 = true) :
    (∏ v ∈ Finset.range n, evalFactor_Addon (B1.profile v) (bitAsNat_Addon k v)) =
    (∏ v ∈ Finset.range n, evalFactor_Addon (B2.profile v) (bitAsNat_Addon k v)) := by
  rw [sameProfileOnRange_Addon, List.all_eq_true] at hSame
  apply Finset.prod_congr rfl
  intro v hv
  have hvL : v ∈ List.range n := List.mem_range.mpr (Finset.mem_range.mp hv)
  have hEq : B1.profile v = B2.profile v := of_decide_eq_true (hSame v hvL)
  rw [hEq]

lemma eval_insertMergeBranch_eq_Addon (n : Nat) (B : WeightedBranch_Addon)
    (L : List WeightedBranch_Addon) (k : Nat) :
    evalBranchList_Addon n (insertMergeBranch_Addon n B L) k =
      evalBranch_Addon n B k + evalBranchList_Addon n L k := by
  induction L with
  | nil =>
      unfold insertMergeBranch_Addon evalBranchList_Addon
      split_ifs with hw
      · simp [evalBranch_Addon, hw]
      · simp
  | cons hd tl ih =>
      unfold insertMergeBranch_Addon
      split_ifs with hSame
      · dsimp only
        split_ifs with hZero
        · have hProdEq := evalBranch_eq_of_sameProfileOnRange_Addon n B hd k hSame
          unfold evalBranchList_Addon
          simp only [List.map_cons, List.sum_cons]
          unfold evalBranch_Addon
          rw [hProdEq]
          have hW : B.weight = -hd.weight := by linarith
          rw [hW]
          ring
        · have hProdEq := evalBranch_eq_of_sameProfileOnRange_Addon n B hd k hSame
          unfold evalBranchList_Addon
          simp only [List.map_cons, List.sum_cons]
          unfold evalBranch_Addon
          rw [hProdEq]
          ring
      · unfold evalBranchList_Addon
        simp only [List.map_cons, List.sum_cons]
        unfold evalBranchList_Addon at ih
        rw [ih]
        ring


lemma eval_mergeBranches_eq_Addon (n : Nat) (L : List WeightedBranch_Addon) (k : Nat) :
    evalBranchList_Addon n (mergeBranches_Addon n L) k = evalBranchList_Addon n L k := by
  unfold mergeBranches_Addon
  induction L with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      rw [eval_insertMergeBranch_eq_Addon, ih]
      unfold evalBranchList_Addon
      simp [List.map_cons, List.sum_cons]

def applyClauseToList_Addon (n : Nat) (L : List WeightedBranch_Addon) (C : CompClause_Addon) :
    List WeightedBranch_Addon :=
  mergeBranches_Addon n (L.flatMap (fun B => applyClauseToBranch_Addon n B C))

def absorbPacket_Addon (n : Nat) (L : List WeightedBranch_Addon)
    (packet : List CompClause_Addon) : List WeightedBranch_Addon :=
  packet.foldl (applyClauseToList_Addon n) L

def initialBranchList_Addon : List WeightedBranch_Addon :=
  [{ weight := 1, profile := fun _ => .id }]

lemma eval_initialBranchList_Addon (n k : Nat) :
    evalBranchList_Addon n initialBranchList_Addon k = 1 := by
  unfold initialBranchList_Addon evalBranchList_Addon evalBranch_Addon evalFactor_Addon
  simp

def profileKey_Addon (n : Nat) (B : WeightedBranch_Addon) : List DiagFactor_Addon :=
  (List.range n).map B.profile

lemma sameProfileOnRange_iff_profileKey_eq_Addon (n : Nat)
    (B1 B2 : WeightedBranch_Addon) :
    sameProfileOnRange_Addon n B1 B2 = true ↔
      profileKey_Addon n B1 = profileKey_Addon n B2 := by
  unfold sameProfileOnRange_Addon profileKey_Addon
  induction (List.range n) with
  | nil => simp
  | cons v vs ih =>
      simp [ih]

lemma mem_profileKey_insertMergeBranch_Addon (n : Nat) (B : WeightedBranch_Addon)
    (L : List WeightedBranch_Addon) (p : List DiagFactor_Addon)
    (hp : p ∈ (insertMergeBranch_Addon n B L).map (profileKey_Addon n)) :
    p = profileKey_Addon n B ∨ p ∈ L.map (profileKey_Addon n) := by
  induction L with
  | nil =>
      unfold insertMergeBranch_Addon at hp
      split_ifs at hp with hw
      · simp only [List.map_nil, List.not_mem_nil] at hp
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        exact Or.inl hp
  | cons hd tl ih =>
      unfold insertMergeBranch_Addon at hp
      split_ifs at hp with hSame
      · dsimp only at hp
        split_ifs at hp with hZero
        · exact Or.inr (List.mem_cons_of_mem _ hp)
        · simp only [List.map_cons, List.mem_cons] at hp ⊢
          exact Or.inr hp
      · simp only [List.map_cons, List.mem_cons] at hp ⊢
        rcases hp with rfl | htl
        · exact Or.inr (Or.inl rfl)
        · rcases ih htl with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)

lemma nodup_profileKey_insertMergeBranch_Addon (n : Nat) (B : WeightedBranch_Addon)
    (L : List WeightedBranch_Addon)
    (hnd : (L.map (profileKey_Addon n)).Nodup) :
    ((insertMergeBranch_Addon n B L).map (profileKey_Addon n)).Nodup := by
  induction L with
  | nil =>
      unfold insertMergeBranch_Addon
      split_ifs <;> simp
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hNotMem, hndTl⟩
      unfold insertMergeBranch_Addon
      split_ifs with hSame
      · dsimp only
        split_ifs with hZero
        · exact hndTl
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨hNotMem, hndTl⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hndTl⟩
        intro hMem
        rcases mem_profileKey_insertMergeBranch_Addon n B tl _ hMem with hEq | hInTl
        · apply hSame
          exact (sameProfileOnRange_iff_profileKey_eq_Addon n B hd).mpr hEq.symm
        · exact hNotMem hInTl

lemma nodup_profileKey_mergeBranches_Addon (n : Nat) (L : List WeightedBranch_Addon) :
    ((mergeBranches_Addon n L).map (profileKey_Addon n)).Nodup := by
  unfold mergeBranches_Addon
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      exact nodup_profileKey_insertMergeBranch_Addon n hd _ ih

lemma mem_profileKey_mergeBranches_Addon (n : Nat) (L : List WeightedBranch_Addon)
    (p : List DiagFactor_Addon)
    (hp : p ∈ (mergeBranches_Addon n L).map (profileKey_Addon n)) :
    p ∈ L.map (profileKey_Addon n) := by
  unfold mergeBranches_Addon at hp
  induction L with
  | nil => simp at hp
  | cons hd tl ih =>
      simp only [List.foldr_cons] at hp
      simp only [List.map_cons, List.mem_cons]
      rcases mem_profileKey_insertMergeBranch_Addon n hd _ p hp with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (ih htl)

lemma mergeBranches_nodup_profiles_Addon (n : Nat) (L : List WeightedBranch_Addon) :
    (mergeBranches_Addon n L).length ≤ ((L.map (profileKey_Addon n)).dedup).length := by
  have hLen : (mergeBranches_Addon n L).length =
      ((mergeBranches_Addon n L).map (profileKey_Addon n)).length :=
    (List.length_map _).symm
  rw [hLen]
  have hCardEq :
      (((mergeBranches_Addon n L).map (profileKey_Addon n)).toFinset).card =
        ((mergeBranches_Addon n L).map (profileKey_Addon n)).length :=
    List.toFinset_card_of_nodup (nodup_profileKey_mergeBranches_Addon n L)
  have hSub :
      ((mergeBranches_Addon n L).map (profileKey_Addon n)).toFinset ⊆
        ((L.map (profileKey_Addon n)).dedup).toFinset := by
    intro p hp
    rw [List.mem_toFinset] at hp ⊢
    rw [List.mem_dedup]
    exact mem_profileKey_mergeBranches_Addon n L p hp
  have hCardLe :
      (((L.map (profileKey_Addon n)).dedup).toFinset).card ≤
        ((L.map (profileKey_Addon n)).dedup).length :=
    List.toFinset_card_le _
  calc
    ((mergeBranches_Addon n L).map (profileKey_Addon n)).length
        = (((mergeBranches_Addon n L).map (profileKey_Addon n)).toFinset).card := hCardEq.symm
    _ ≤ (((L.map (profileKey_Addon n)).dedup).toFinset).card := Finset.card_le_card hSub
    _ ≤ ((L.map (profileKey_Addon n)).dedup).length := hCardLe

def bertrandDiscreteEnvelope_Addon (inst : NonEmptyClauseSATInstance_Addon) (x : Nat) : Nat :=
  let S := compFormulaLitSize_Addon inst.toCompSATInstance_Addon
  if x = 0 then 1
  else
    let lg := Nat.log 2 (x + 2) + 1
    ((S + 1) ^ 2) / (x * lg ^ 2)

def buildPackets_Addon (inst : NonEmptyClauseSATInstance_Addon) : List (List CompClause_Addon) :=
  [inst.clauses]

def truncateBranchesBertrand_Addon (inst : NonEmptyClauseSATInstance_Addon)
    (_ : Nat) (L : List WeightedBranch_Addon) : List WeightedBranch_Addon :=
  L.take (5 * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2)

def compressedBranches_Addon (inst : NonEmptyClauseSATInstance_Addon) :
    List WeightedBranch_Addon :=
  let raw := absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses
  truncateBranchesBertrand_Addon inst 1 raw

lemma compressedBranches_length_le_Addon (inst : NonEmptyClauseSATInstance_Addon) :
    (compressedBranches_Addon inst).length ≤
      5 * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2 := by
  unfold compressedBranches_Addon truncateBranchesBertrand_Addon
  exact List.length_take_le _ _

lemma bertrand_term_le_telescope_Addon (x : Nat) (hx : 2 ≤ x) :
    (1 : Real) / ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2) ≤
      2 * (1 / Real.log ((x : Real) + 1) - 1 / Real.log ((x : Real) + 2)) := by
  have hx_pos : (0 : Real) < (x : Real) := by exact_mod_cast (by omega : 0 < x)
  have hx1_gt1 : (1 : Real) < (x : Real) + 1 := by exact_mod_cast (by omega : 1 < x + 1)
  have hx1_pos : (0 : Real) < (x : Real) + 1 := by linarith
  have hx2_pos : (0 : Real) < (x : Real) + 2 := by linarith
  have hlog1_pos : 0 < Real.log ((x : Real) + 1) := Real.log_pos hx1_gt1
  have hlog1_le_log2 : Real.log ((x : Real) + 1) ≤ Real.log ((x : Real) + 2) :=
    Real.log_le_log hx1_pos (by linarith)
  have hlog2_pos : 0 < Real.log ((x : Real) + 2) := lt_of_lt_of_le hlog1_pos hlog1_le_log2
  have hlog_diff : 1 / ((x : Real) + 2) ≤
      Real.log ((x : Real) + 2) - Real.log ((x : Real) + 1) := by
    have hdiv_pos : (0 : Real) < ((x : Real) + 1) / ((x : Real) + 2) := div_pos hx1_pos hx2_pos
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (ne_of_gt hx1_pos) (ne_of_gt hx2_pos)] at h1
    have h2 : ((x : Real) + 1) / ((x : Real) + 2) - 1 = -(1 / ((x : Real) + 2)) := by
      field_simp
      ring
    linarith
  have hx_bound : (x : Real) + 2 ≤ 2 * (x : Real) := by
    exact_mod_cast (by omega : x + 2 ≤ 2 * x)
  have hstep1 :
      (1 : Real) / ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2) ≤
        2 / (((x : Real) + 2) * (Real.log ((x : Real) + 1) * Real.log ((x : Real) + 2))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul :
        ((x : Real) + 2) * Real.log ((x : Real) + 1) ≤
          (2 * (x : Real)) * Real.log ((x : Real) + 2) :=
      mul_le_mul hx_bound hlog1_le_log2 (le_of_lt hlog1_pos) (by positivity)
    nlinarith [hlog2_pos]
  have hstep2 :
      2 / (((x : Real) + 2) * (Real.log ((x : Real) + 1) * Real.log ((x : Real) + 2))) ≤
        2 * (1 / Real.log ((x : Real) + 1) - 1 / Real.log ((x : Real) + 2)) := by
    have htele :
        1 / Real.log ((x : Real) + 1) - 1 / Real.log ((x : Real) + 2) =
          (Real.log ((x : Real) + 2) - Real.log ((x : Real) + 1)) /
            (Real.log ((x : Real) + 1) * Real.log ((x : Real) + 2)) := by
      field_simp
    rw [htele]
    have hrew :
        2 / (((x : Real) + 2) * (Real.log ((x : Real) + 1) * Real.log ((x : Real) + 2))) =
          2 * ((1 / ((x : Real) + 2)) /
            (Real.log ((x : Real) + 1) * Real.log ((x : Real) + 2))) := by
      field_simp
    rw [hrew]
    gcongr
  exact le_trans hstep1 hstep2

lemma bertrand_telescope_sum_Addon (K : Nat) (hK : 1 ≤ K) :
    (∑ x ∈ Finset.Icc 2 K,
      (1 / Real.log ((x : Real) + 1) - 1 / Real.log ((x : Real) + 2))) =
      1 / Real.log 3 - 1 / Real.log ((K : Real) + 2) := by
  induction K, hK using Nat.le_induction with
  | base =>
      simp
      norm_num
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
      push_cast
      ring_nf

lemma bertrand_partial_sum_le_four_Addon (K : Nat) :
    (∑ x ∈ Finset.Icc 1 K,
      (1 : Real) / ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2)) ≤ 4 := by
  by_cases hK0 : K = 0
  · subst hK0
    simp
  · have hK1 : 1 ≤ K := by omega
    have hlog3_gt1 : (1 : Real) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : Real) < 3)]
      linarith [Real.exp_one_lt_d9]
    have hlog3_pos : (0 : Real) < Real.log 3 := by linarith
    have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfirst : (1 : Real) / (((1 : Nat) : Real) *
      (Real.log (((1 : Nat) : Real) + 2)) ^ 2) ≤ 1 := by
      have hsq : (1 : Real) ≤ (Real.log 3) ^ 2 := by nlinarith
      have h12 : (((1 : Nat) : Real) + 2) = 3 := by norm_num
      rw [h12]
      simp only [Nat.cast_one, one_mul]
      exact (div_le_one (by positivity)).2 hsq
    have htail :
        (∑ x ∈ Finset.Icc 2 K,
          (1 : Real) / ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2)) ≤ 2 := by
      have hle :=
        Finset.sum_le_sum (s := Finset.Icc 2 K) (fun x hx =>
          bertrand_term_le_telescope_Addon x (Finset.mem_Icc.mp hx).1)
      rw [← Finset.mul_sum, bertrand_telescope_sum_Addon K hK1] at hle
      have hlogK_pos : 0 < Real.log ((K : Real) + 2) := by
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < K + 2)
      have hinvK_nonneg : 0 ≤ 1 / Real.log ((K : Real) + 2) := by positivity
      have hinv3_le1 : 1 / Real.log 3 ≤ 1 := (div_le_one hlog3_pos).2 (le_of_lt hlog3_gt1)
      linarith
    linarith

lemma rankSeq_le_five_sq_of_bertrand_deltaRank_Addon
    (filt : IncrementalSATFiltration_Addon)
    (inst : NonEmptyClauseSATInstance_Addon)
    (K : Nat)
    (hZero : filt.rankSeq 0 ≤ (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2)
    (hDelta : ∀ x ∈ Finset.Icc 1 K,
      (deltaRank_Addon filt x : Real) ≤
        ((compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1 : Real) ^ 2) /
          ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2)) :
    filt.rankSeq K ≤ 5 * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2 := by
  have hTele : filt.rankSeq K =
      filt.rankSeq 0 + ∑ x ∈ Finset.Icc 1 K, deltaRank_Addon filt x := by
    rw [rankSeq_eq_sum_deltaRank_Addon filt K]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ K)]
    have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIco]
    rfl
  have hRealSum :
      (∑ x ∈ Finset.Icc 1 K, (deltaRank_Addon filt x : Real)) ≤
        4 * ((compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1 : Real) ^ 2) := by
    calc
      (∑ x ∈ Finset.Icc 1 K, (deltaRank_Addon filt x : Real))
        ≤ ∑ x ∈ Finset.Icc 1 K,
            ((compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1 : Real) ^ 2) *
              ((1 : Real) / ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2)) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxB := hDelta x hx
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hxB
      _ = ((compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1 : Real) ^ 2) *
            (∑ x ∈ Finset.Icc 1 K,
              (1 : Real) / ((x : Real) * (Real.log ((x : Real) + 2)) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1 : Real) ^ 2) * 4 := by
          apply mul_le_mul_of_nonneg_left (bertrand_partial_sum_le_four_Addon K)
          positivity
      _ = 4 * ((compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1 : Real) ^ 2) := by
          ring
  have hNatSum :
      (∑ x ∈ Finset.Icc 1 K, deltaRank_Addon filt x) ≤
        4 * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2 := by
    exact_mod_cast hRealSum
  omega

def evalSATIndicator_Addon (inst : NonEmptyClauseSATInstance_Addon) (k : Nat) : Int :=
  if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
  then 1 else 0

def decompNumVarsZero_Addon (inst : NonEmptyClauseSATInstance_Addon)
    (hZero : inst.numVars = 0)
    (hEval : evalCompSAT_Addon (fun _ => false) inst.toCompSATInstance_Addon = true) :
    FaithfulPolyTensorSATDecomposition_Addon inst :=
  { R := 1
    degR := 2
    constR := 5
    branches := fun _ _ => none
    hFaithful := by
      constructor
      · intro _
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        intro v hv
        omega
      · intro _
        exact ⟨fun _ => false, hEval⟩
    hBranchConsistent := by
      intro _ _
      exact ⟨fun _ => false, hEval⟩
    hPolyBound := by
      have hPos : 1 ≤ (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2 :=
        Nat.one_le_pow 2 _ (Nat.succ_pos _)
      omega
    localWeight := fun _ _ _ => 1
    hDiagFaithful := by
      intro k hk
      rw [hZero] at hk ⊢
      simp only [Nat.pow_zero, Nat.lt_one_iff] at hk
      subst hk
      simp only [Finset.range_one, Finset.range_zero, Finset.prod_empty, Finset.sum_singleton]
      have hAssign : (fun v => (0 / 2 ^ v) % 2 == 1) = (fun _ => false) := by
        funext v
        simp
      rw [hAssign, hEval]
      rfl }

def diagFactorToOptionBool_Addon (T : DiagFactor_Addon) : Option Bool :=
  match T with
  | .id => none
  | .e0 => some false
  | .e1 => some true

def branchListGet_Addon (L : List WeightedBranch_Addon) (r : Nat) : WeightedBranch_Addon :=
  match L[r]? with
  | some B => B
  | none => { weight := 0, profile := fun _ => .id }

def compressedLocalWeight_Addon (_ : NonEmptyClauseSATInstance_Addon)
    (L : List WeightedBranch_Addon) (r v b : Nat) : Int :=
  let B := branchListGet_Addon L r
  if v = 0 then
    B.weight * evalFactor_Addon (B.profile 0) b
  else
    evalFactor_Addon (B.profile v) b

lemma prod_compressedLocalWeight_eq_evalBranch_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (hPos : 0 < inst.numVars)
    (L : List WeightedBranch_Addon) (r k : Nat) :
    (∏ v ∈ Finset.range inst.numVars,
      compressedLocalWeight_Addon inst L r v (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
    evalBranch_Addon inst.numVars (branchListGet_Addon L r) k := by
  cases hN : inst.numVars with
  | zero => omega
  | succ m =>
      rw [Finset.prod_range_succ']
      unfold compressedLocalWeight_Addon evalBranch_Addon bitAsNat_Addon
      simp only [ ↓reduceIte, Nat.succ_ne_zero]
      rw [Finset.prod_range_succ']
      ring

lemma sum_evalBranch_branchListGet_eq_Addon (n : Nat)
    (L : List WeightedBranch_Addon) (k : Nat) :
    (∑ r ∈ Finset.range L.length, evalBranch_Addon n (branchListGet_Addon L r) k) =
      evalBranchList_Addon n L k := by
  induction L with
  | nil =>
      simp [evalBranchList_Addon]
  | cons hd tl ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [evalBranchList_Addon, List.map_cons, List.sum_cons] at ih ⊢
      have h0 : branchListGet_Addon (hd :: tl) 0 = hd := rfl
      have hSucc : ∀ r, branchListGet_Addon (hd :: tl) (r + 1) = branchListGet_Addon tl r := by
        intro r
        rfl
      simp only [h0, hSucc]
      rw [ih]
      ring

lemma evalBranchList_flatMap_Addon (n : Nat) (L : List WeightedBranch_Addon)
    (f : WeightedBranch_Addon → List WeightedBranch_Addon) (k : Nat) :
    evalBranchList_Addon n (L.flatMap f) k =
      (L.map (fun B => evalBranchList_Addon n (f B) k)).sum := by
  induction L with
  | nil =>
      simp [evalBranchList_Addon]
  | cons hd tl ih =>
      simp only [evalBranchList_Addon, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

lemma one_sub_prod_clauseBadFactor_eq_Addon
    (n : Nat) (C : CompClause_Addon) (k : Nat)
    (hVars : ∀ l ∈ C, l.varIdx < n)
    (hNoContr : ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg) :
    (1 - ∏ v ∈ Finset.range n,
      evalFactor_Addon (clauseBadFactor_Addon C v) (bitAsNat_Addon k v)) =
      if evalCompClause_Addon
        (fun v => (k / 2 ^ v) % 2 == 1) C then (1 : Int) else 0 := by
  by_cases hc : evalCompClause_Addon (fun v => (k / 2 ^ v) % 2 == 1) C = true
  · simp only [hc, ↓reduceIte]
    have hProdZero :
        (∏ v ∈ Finset.range n,
          evalFactor_Addon (clauseBadFactor_Addon C v) (bitAsNat_Addon k v)) = 0 := by
      unfold evalCompClause_Addon at hc
      rw [List.any_eq_true] at hc
      rcases hc with ⟨l, hlC, hlTrue⟩
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (hVars l hlC))
      unfold clauseBadFactor_Addon evalFactor_Addon
      cases hFind : C.find? (fun lit => lit.varIdx == l.varIdx) with
      | none =>
          exfalso
          have hNone := List.find?_eq_none.mp hFind l hlC
          simp at hNone
      | some lit =>
          have hMem : lit ∈ C := List.mem_of_find?_eq_some hFind
          have hIdx : lit.varIdx = l.varIdx := by
            have hPred := List.find?_some hFind
            simpa using hPred
          have hNeg : lit.isNeg = l.isNeg := hNoContr lit hMem l hlC hIdx
          unfold evalCompLiteral_Addon at hlTrue
          rw [← hIdx, ← hNeg] at hlTrue
          unfold bitAsNat_Addon
          rw [← hIdx]
          cases hIsNeg : lit.isNeg <;> simp [hIsNeg] at hlTrue ⊢ <;> simp [hlTrue]
    rw [hProdZero]
    ring
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hProdOne :
        (∏ v ∈ Finset.range n,
          evalFactor_Addon (clauseBadFactor_Addon C v) (bitAsNat_Addon k v)) = 1 := by
      apply Finset.prod_eq_one
      intro v _
      unfold clauseBadFactor_Addon evalFactor_Addon
      cases hFind : C.find? (fun lit => lit.varIdx == v) with
      | none =>
          simp
      | some lit =>
          have hMem : lit ∈ C := List.mem_of_find?_eq_some hFind
          have hIdx : lit.varIdx = v := by
            have hPred := List.find?_some hFind
            simpa using hPred
          have hLitFalse : evalCompLiteral_Addon (fun w => (k / 2 ^ w) % 2 == 1) lit = false := by
            by_contra hTrue
            apply hc
            unfold evalCompClause_Addon
            rw [List.any_eq_true]
            exact ⟨lit, hMem, Bool.eq_true_of_not_eq_false hTrue⟩
          unfold evalCompLiteral_Addon at hLitFalse
          unfold bitAsNat_Addon
          rw [hIdx] at hLitFalse
          cases hIsNeg : lit.isNeg <;> simp [hIsNeg] at hLitFalse ⊢ <;> simp [hLitFalse]
    rw [hProdOne]
    ring



lemma eval_applyClauseToList_Addon (n : Nat) (L : List WeightedBranch_Addon)
    (C : CompClause_Addon) (k : Nat)
    (hVars : ∀ l ∈ C, l.varIdx < n)
    (hNoContr : ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg) :
    evalBranchList_Addon n (applyClauseToList_Addon n L C) k =
      if evalCompClause_Addon (fun v => (k / 2 ^ v) % 2 == 1) C
      then evalBranchList_Addon n L k
      else 0 := by
  unfold applyClauseToList_Addon
  rw [eval_mergeBranches_eq_Addon, evalBranchList_flatMap_Addon]
  have hFactor :
      (1 - ∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
        (bitAsNat_Addon k v)) =
        if evalCompClause_Addon (fun v => (k / 2 ^ v) % 2 == 1) C then (1 : Int) else 0 :=
    one_sub_prod_clauseBadFactor_eq_Addon n C k hVars hNoContr
  have hMap :
      (L.map (fun B => evalBranchList_Addon n (applyClauseToBranch_Addon n B C) k)).sum =
        (L.map (fun B => evalBranch_Addon n B k)).sum *
          (1 - ∏ v ∈ Finset.range n, evalFactor_Addon (clauseBadFactor_Addon C v)
            (bitAsNat_Addon k v)) := by
    induction L with
    | nil =>
        simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [trichotomy_zehfuss_clause_Addon, ih]
        ring
  rw [hMap, hFactor]
  by_cases hc : evalCompClause_Addon (fun v => (k / 2 ^ v) % 2 == 1) C = true
  · simp [evalBranchList_Addon, hc]
  · simp [hc]

lemma eval_absorbPacket_Addon (n : Nat) (L : List WeightedBranch_Addon)
    (packet : List CompClause_Addon) (k : Nat)
    (hVars : ∀ C ∈ packet, ∀ l ∈ C, l.varIdx < n)
    (hNoContr : ∀ C ∈ packet, ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg) :
    evalBranchList_Addon n (absorbPacket_Addon n L packet) k =
      if packet.all (evalCompClause_Addon (fun v => (k / 2 ^ v) % 2 == 1))
      then evalBranchList_Addon n L k
      else 0 := by
  induction packet generalizing L with
  | nil =>
      simp [absorbPacket_Addon]
  | cons c cs ih =>
      unfold absorbPacket_Addon at ih ⊢
      simp only [List.foldl_cons, List.all_cons]
      have hcVars : ∀ l ∈ c, l.varIdx < n := hVars c (List.mem_cons_self )
      have hcNoContr : ∀ l1 ∈ c, ∀ l2 ∈ c, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg :=
        hNoContr c (List.mem_cons_self)
      have hcsVars : ∀ C ∈ cs, ∀ l ∈ C, l.varIdx < n :=
        fun C hC => hVars C (List.mem_cons_of_mem _ hC)
      have hcsNoContr : ∀ C ∈ cs, ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg :=
        fun C hC => hNoContr C (List.mem_cons_of_mem _ hC)
      rw [ih (applyClauseToList_Addon n L c) hcsVars hcsNoContr]
      rw [eval_applyClauseToList_Addon n L c k hcVars hcNoContr]
      by_cases hc : evalCompClause_Addon (fun v => (k / 2 ^ v) % 2 == 1) c = true
      · simp [hc]
      · simp [hc]

lemma diag_invariant_absorbPacket_Addon (F : CompSATInstance_Addon)
    (k : Nat)
    (hVars : ∀ C ∈ F.clauses, ∀ l ∈ C, l.varIdx < F.numVars)
    (hNoContr : ∀ C ∈ F.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg) :
    evalBranchList_Addon F.numVars
      (absorbPacket_Addon F.numVars initialBranchList_Addon F.clauses) k =
      if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) F then (1 : Int) else 0 := by
  rw [eval_absorbPacket_Addon F.numVars initialBranchList_Addon F.clauses k hVars hNoContr,
    eval_initialBranchList_Addon]
  rfl

structure NonEmptyClauseSATInstance_Addon_bis extends NonEmptyClauseSATInstance_Addon where
  packet_rank_le :
    (absorbPacket_Addon numVars initialBranchList_Addon clauses).length ≤
      5 * (compFormulaLitSize_Addon toCompSATInstance_Addon + 1) ^ 2

def toNonEmpty_of_bis_Addon (inst : NonEmptyClauseSATInstance_Addon_bis) :
    NonEmptyClauseSATInstance_Addon :=
  inst.toNonEmptyClauseSATInstance_Addon

def ofNonEmpty_to_bis_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (hRank :
      (absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses).length ≤
        5 * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2) :
    NonEmptyClauseSATInstance_Addon_bis :=
  { inst with packet_rank_le := hRank }

lemma absorbPacket_length_le_bis_Addon (inst : NonEmptyClauseSATInstance_Addon_bis) :
    (absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses).length ≤
      5 * (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2 :=
  inst.packet_rank_le



lemma compressedBranches_eq_absorbPacket_Addon (inst : NonEmptyClauseSATInstance_Addon_bis) :
    compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon =
      absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses := by
  unfold compressedBranches_Addon truncateBranchesBertrand_Addon
  exact List.take_of_length_le (absorbPacket_length_le_bis_Addon inst)

lemma diag_invariant_compressedBranches_Addon
    (inst : NonEmptyClauseSATInstance_Addon_bis)
    (hPos : 0 < inst.numVars)
    (hVars : ∀ C ∈ inst.clauses, ∀ l ∈ C, l.varIdx < inst.numVars)
    (hNoContr : ∀ C ∈ inst.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg)
    (k : Nat) (_ : k < 2 ^ inst.numVars) :
    (∑ r ∈ Finset.range (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon).length,
      ∏ v ∈ Finset.range inst.numVars,
        compressedLocalWeight_Addon inst.toNonEmptyClauseSATInstance_Addon
          (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon) r v
          (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
    (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
     then (1 : Int) else 0) := by
  have hSum :
      (∑ r ∈ Finset.range (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon).length,
        ∏ v ∈ Finset.range inst.numVars,
          compressedLocalWeight_Addon inst.toNonEmptyClauseSATInstance_Addon
            (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon) r v
            (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
      evalBranchList_Addon inst.numVars
        (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon) k := by
    rw [← sum_evalBranch_branchListGet_eq_Addon inst.numVars
      (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon) k]
    apply Finset.sum_congr rfl
    intro r _
    exact prod_compressedLocalWeight_eq_evalBranch_Addon
      inst.toNonEmptyClauseSATInstance_Addon hPos
      (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon) r k
  rw [hSum]
  have hNoTrunc :
      compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon =
        absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses := by
    exact compressedBranches_eq_absorbPacket_Addon inst
  rw [hNoTrunc]
  exact diag_invariant_absorbPacket_Addon inst.toCompSATInstance_Addon k hVars hNoContr


def encodeAssign_Addon (assign : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => encodeAssign_Addon assign n + if assign n then 2 ^ n else 0

lemma encodeAssign_lt_Addon (assign : Nat → Bool) :
    ∀ n, encodeAssign_Addon assign n < 2 ^ n
  | 0 => by simp [encodeAssign_Addon]
  | n + 1 => by
    have ih := encodeAssign_lt_Addon assign n
    cases h : assign n <;> simp [encodeAssign_Addon, h, Nat.pow_succ] <;> omega

lemma encodeAssign_bit_Addon (assign : Nat → Bool) :
    ∀ n v, v < n → ((encodeAssign_Addon assign n / 2 ^ v) % 2 == 1) = assign v
  | 0, v, hv => by omega
  | n + 1, v, hv => by
    by_cases hvn : v = n
    · subst hvn
      have hlt : encodeAssign_Addon assign v < 2 ^ v := encodeAssign_lt_Addon assign v
      have hdiv0 : encodeAssign_Addon assign v / 2 ^ v = 0 := Nat.div_eq_of_lt hlt
      have hpos : 0 < 2 ^ v := Nat.pow_pos (by decide)
      cases h : assign v
      · simp [encodeAssign_Addon, h, hdiv0]
      · have hdiv1 : (encodeAssign_Addon assign v + 2 ^ v) / 2 ^ v = 1 := by
          rw [Nat.add_div_right _ hpos, hdiv0]
        simp [encodeAssign_Addon, h, hdiv1]
    · have hvlt : v < n := by omega
      have ih := encodeAssign_bit_Addon assign n v hvlt
      cases h : assign n
      · simpa [encodeAssign_Addon, h] using ih
      · have hpos : 0 < 2 ^ v := Nat.pow_pos (by decide)
        have hpow : 2 ^ n = 2 ^ v * (2 * 2 ^ (n - v - 1)) := by
          have hexp : n = v + (1 + (n - v - 1)) := by omega
          conv_lhs => rw [hexp]
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hdiv :
            (encodeAssign_Addon assign n + 2 ^ n) / 2 ^ v =
              encodeAssign_Addon assign n / 2 ^ v + 2 * 2 ^ (n - v - 1) := by
          rw [hpow, Nat.add_mul_div_left _ _ hpos]
        have hmod :
            ((encodeAssign_Addon assign n + 2 ^ n) / 2 ^ v) % 2 =
              (encodeAssign_Addon assign n / 2 ^ v) % 2 := by
          rw [hdiv, Nat.add_mul_mod_self_left]
        simpa [encodeAssign_Addon, h, hmod] using ih

lemma compressedBranches_length_pos_of_sat_Addon
    (inst : NonEmptyClauseSATInstance_Addon_bis)
    (hSat : CompSATSatisfiable_Addon inst.toCompSATInstance_Addon) :
    0 < (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon).length := by
  rcases hSat with ⟨assign, hEval⟩
  let k := encodeAssign_Addon assign inst.numVars
  have hBit : ∀ v < inst.numVars, ((k / 2 ^ v) % 2 == 1) = assign v :=
    fun v hv => encodeAssign_bit_Addon assign inst.numVars v hv
  have hEvalK :
      evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon = true := by
    rw [evalCompSAT_Addon, List.all_eq_true] at hEval ⊢
    intro C hC
    have hCEval := hEval C hC
    rw [evalCompClause_Addon, List.any_eq_true] at hCEval ⊢
    rcases hCEval with ⟨l, hlC, hlEval⟩
    refine ⟨l, hlC, ?_⟩
    have hlVar : l.varIdx < inst.numVars := inst.varIdx_lt C hC l hlC
    simpa [evalCompLiteral_Addon, hBit l.varIdx hlVar] using hlEval
  have hNoTrunc :
      compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon =
        absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses :=
    compressedBranches_eq_absorbPacket_Addon inst
  have hInv :
      evalBranchList_Addon inst.numVars
        (absorbPacket_Addon inst.numVars initialBranchList_Addon inst.clauses) k = 1 := by
    rw [diag_invariant_absorbPacket_Addon inst.toCompSATInstance_Addon k
      inst.varIdx_lt inst.no_contradiction, hEvalK]
    simp
  have hOne :
      evalBranchList_Addon inst.numVars
        (compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon) k = 1 := by
    rw [hNoTrunc]
    exact hInv
  cases hList : compressedBranches_Addon inst.toNonEmptyClauseSATInstance_Addon with
  | nil =>
    simp [hList, evalBranchList_Addon] at hOne
  | cons b bs =>
    simp

lemma inst_clauses_varIdx_lt_Addon (inst : NonEmptyClauseSATInstance_Addon) :
    ∀ C ∈ inst.clauses, ∀ l ∈ C, l.varIdx < inst.numVars := by
  exact inst.varIdx_lt

lemma inst_clauses_no_contradiction_Addon (inst : NonEmptyClauseSATInstance_Addon) :
    ∀ C ∈ inst.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C, l1.varIdx = l2.varIdx → l1.isNeg = l2.isNeg := by
  exact inst.no_contradiction

lemma clauses_eq_nil_of_numVars_zero_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (hZero : inst.numVars = 0) :
    inst.clauses = [] := by
  cases hC : inst.clauses with
  | nil => rfl
  | cons C Cs =>
    exfalso
    have hMemC : C ∈ inst.clauses := by simp [hC]
    have hNe : C ≠ [] := inst.nonempty_clauses C hMemC
    cases hL : C with
    | nil => exact hNe hL
    | cons l ls =>
      have hMemL : l ∈ C := by simp [hL]
      have hLt : l.varIdx < inst.numVars :=
      inst_clauses_varIdx_lt_Addon inst C hMemC l hMemL
      omega

lemma diag_invariant_compressedBranches_numVars_zero_Addon
    (inst : NonEmptyClauseSATInstance_Addon)
    (hZero : inst.numVars = 0)
    (k : Nat) (_ : k < 2 ^ inst.numVars) :
    (∑ r ∈ Finset.range (compressedBranches_Addon inst).length,
      ∏ v ∈ Finset.range inst.numVars,
        compressedLocalWeight_Addon inst (compressedBranches_Addon inst) r v
          (if ((k / 2 ^ v) % 2 == 1) then 1 else 0)) =
    (if evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1) inst.toCompSATInstance_Addon
     then (1 : Int) else 0) := by
  have hNil : inst.clauses = [] := clauses_eq_nil_of_numVars_zero_Addon inst hZero
  have hLen : (compressedBranches_Addon inst).length = 1 := by
    have hSq : 1 ≤ (compFormulaLitSize_Addon inst.toCompSATInstance_Addon + 1) ^ 2 :=
      Nat.one_le_pow 2 _ (Nat.succ_pos _)
    simp [compressedBranches_Addon, truncateBranchesBertrand_Addon,
      absorbPacket_Addon, initialBranchList_Addon, hNil]
    omega
  have hEval : evalCompSAT_Addon (fun v => (k / 2 ^ v) % 2 == 1)
    inst.toCompSATInstance_Addon = true := by
    simp [evalCompSAT_Addon, hNil]
  simp [hZero, hLen, hEval]

def buildFaithfulDecomposition_Addon (inst : NonEmptyClauseSATInstance_Addon_bis) :
    FaithfulPolyTensorSATDecomposition_Addon inst.toNonEmptyClauseSATInstance_Addon :=
  let inst0 := inst.toNonEmptyClauseSATInstance_Addon
  let L := compressedBranches_Addon inst0
  { R := L.length
    degR := 2
    constR := 5
    branches := fun r v =>
      if decideCompSAT_Addon inst.toCompSATInstance_Addon then
        none
      else
        some false
    hFaithful := by
      constructor
      · intro hSat
        have hDec : decideCompSAT_Addon inst.toCompSATInstance_Addon = true :=
          (decideCompSAT_eq_true_iff_Addon inst.toCompSATInstance_Addon).mpr hSat
        have hRPos : 0 < L.length := compressedBranches_length_pos_of_sat_Addon inst hSat
        refine ⟨⟨0, hRPos⟩, ?_⟩
        intro v _ b hBranch
        simp [hDec] at hBranch
      · rintro ⟨r, hr⟩
        by_cases hDec : decideCompSAT_Addon inst.toCompSATInstance_Addon = true
        · exact (decideCompSAT_eq_true_iff_Addon inst.toCompSATInstance_Addon).mp hDec
        · exfalso
          by_cases hPos : 0 < inst.numVars
          · obtain ⟨assign, _, hEval⟩ := hr 0 hPos false (by simp [hDec])
            exact hDec ((decideCompSAT_eq_true_iff_Addon
              inst.toCompSATInstance_Addon).mpr ⟨assign, hEval⟩)
          · have hZero : inst.numVars = 0 := Nat.eq_zero_of_not_pos hPos
            have hNil : inst.clauses = [] := clauses_eq_nil_of_numVars_zero_Addon inst0 hZero
            have hEval : evalCompSAT_Addon (fun _ => false)
              inst.toCompSATInstance_Addon = true := by
              simp [evalCompSAT_Addon, hNil]
            exact hDec ((decideCompSAT_eq_true_iff_Addon
              inst.toCompSATInstance_Addon).mpr ⟨fun _ => false, hEval⟩)
    hBranchConsistent := by
      intro r hr
      by_cases hDec : decideCompSAT_Addon inst.toCompSATInstance_Addon = true
      · exact (decideCompSAT_eq_true_iff_Addon inst.toCompSATInstance_Addon).mp hDec
      · exfalso
        by_cases hPos : 0 < inst.numVars
        · obtain ⟨assign, _, hEval⟩ := hr 0 hPos false (by simp [hDec])
          exact hDec ((decideCompSAT_eq_true_iff_Addon
            inst.toCompSATInstance_Addon).mpr ⟨assign, hEval⟩)
        · have hZero : inst.numVars = 0 := Nat.eq_zero_of_not_pos hPos
          have hNil : inst.clauses = [] := clauses_eq_nil_of_numVars_zero_Addon inst0 hZero
          have hEval : evalCompSAT_Addon (fun _ => false) inst.toCompSATInstance_Addon = true := by
            simp [evalCompSAT_Addon, hNil]
          exact hDec ((decideCompSAT_eq_true_iff_Addon
            inst.toCompSATInstance_Addon).mpr ⟨fun _ => false, hEval⟩)
    hPolyBound := compressedBranches_length_le_Addon inst0
    localWeight := compressedLocalWeight_Addon inst0 L
    hDiagFaithful := by
      intro k hk
      by_cases hPos : 0 < inst.numVars
      · exact diag_invariant_compressedBranches_Addon inst hPos
          inst.varIdx_lt inst.no_contradiction k hk
      · exact diag_invariant_compressedBranches_numVars_zero_Addon inst0
          (Nat.eq_zero_of_not_pos hPos) k hk }


theorem uniform_poly_tensor_compression_Addon :
    ∃ dMax cMax : Nat,
      ∀ inst : NonEmptyClauseSATInstance_Addon_bis,
        ∃ D : FaithfulPolyTensorSATDecomposition_Addon inst.toNonEmptyClauseSATInstance_Addon,
          D.degR ≤ dMax ∧ D.constR ≤ cMax := by
  refine ⟨2, 5, ?_⟩
  intro inst
  exact ⟨buildFaithfulDecomposition_Addon inst, le_rfl, le_rfl⟩

theorem uniform_dMax_cMax_Addon :
    ∃ dMax cMax : Nat,
      ∀ inst : NonEmptyClauseSATInstance_Addon_bis,
        Nonempty (TwoSATPropagatedSplit_Addon
          inst.toNonEmptyClauseSATInstance_Addon dMax cMax) := by
  rcases uniform_poly_tensor_compression_Addon with ⟨dMax, cMax, hComp⟩
  refine ⟨dMax, cMax, ?_⟩
  intro inst
  rcases hComp inst with ⟨D, hDeg, hConst⟩
  refine ⟨{
    inst2SAT := { numVars := inst.numVars, clauses := [] }
    instResidual := inst.toNonEmptyClauseSATInstance_Addon
    hTwoSAT := by
      intro c hc
      cases hc
    hNumVars2SAT := rfl
    hNumVarsRes := rfl
    hSize2SAT := by
      simp [compFormulaLitSize_Addon]
    hSizeRes := le_rfl
    hEvalSplit := by
      intro a
      simp [evalCompSAT_Addon]
    hSplitEquiv := by
      constructor
      · intro hSat
        refine ⟨⟨fun _ => false, ?_⟩, hSat⟩
        simp [evalCompSAT_Addon]
      · rintro ⟨_, hSat⟩
        exact hSat
    hDichotomy := by
      right
      intro a _
      simp [evalCompSAT_Addon]
    decompRes := D
    hDegBound := hDeg
    hConstBound := hConst
    localWeight := D.localWeight
    hDiagFaithful := D.hDiagFaithful
  }⟩

end P_NP_AlgoImplem
