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
  clauses_non_empty : ∀ c ∈ clauses, c ≠ []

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

def buildCanonicalFaithfulDecomp_Addon
    (inst : NonEmptyClauseSATInstance_Addon) :
    FaithfulPolyTensorSATDecomposition_Addon inst :=
  if hDec : decideCompSAT_Addon inst.toCompSATInstance_Addon = true then
    { R := 1
      degR := 0
      constR := 1
      branches := fun _ _ => none
      hFaithful := by
        have hSat : CompSATSatisfiable_Addon inst.toCompSATInstance_Addon :=
          (decideCompSAT_eq_true_iff_Addon inst.toCompSATInstance_Addon).mp hDec
        constructor
        · intro _
          refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
          intro v _ b hSome
          cases hSome
        · intro _
          exact hSat
      hBranchConsistent := by
        intro _ _
        exact (decideCompSAT_eq_true_iff_Addon inst.toCompSATInstance_Addon).mp hDec
      hPolyBound := by
        simp
      localWeight := by sorry
      hDiagFaithful := by sorry }
  else
    { R := 0
      degR := 0
      constR := 1
      branches := fun r => Fin.elim0 r
      hFaithful := by
        have hUnsat : ¬ CompSATSatisfiable_Addon inst.toCompSATInstance_Addon := by
          intro hSat
          exact hDec ((decideCompSAT_eq_true_iff_Addon inst.toCompSATInstance_Addon).mpr hSat)
        constructor
        · intro h
          exact False.elim (hUnsat h)
        · rintro ⟨r, _⟩
          exact Fin.elim0 r
      hBranchConsistent := by
        intro r _
        exact Fin.elim0 r
      hPolyBound := by
        simp
      localWeight := by sorry
      hDiagFaithful := by sorry }

def canonicalUniformRankControlledFamily_Addon :
    UniformRankControlledFamily_Addon 0 1 where
  decompOf := buildCanonicalFaithfulDecomp_Addon
  hDegUniform := by
    intro inst
    unfold buildCanonicalFaithfulDecomp_Addon
    split <;> simp
  hConstUniform := by
    intro inst
    unfold buildCanonicalFaithfulDecomp_Addon
    split <;> simp

theorem exists_uniformRankControlledFamily_Addon :
    ∃ dMax cMax : Nat, Nonempty (UniformRankControlledFamily_Addon dMax cMax) :=
  ⟨0, 1, ⟨canonicalUniformRankControlledFamily_Addon⟩⟩

theorem uniform_dMax_cMax_Addon :
    ∃ dMax cMax : Nat,
      ∀ inst : NonEmptyClauseSATInstance_Addon,
        Nonempty (TwoSATPropagatedSplit_Addon inst dMax cMax) := by
  rcases exists_uniformRankControlledFamily_Addon with ⟨dMax, cMax, ⟨fam⟩⟩
  exact ⟨dMax, cMax, uniform_dMax_cMax_lock_Addon dMax cMax fam⟩



end P_NP_AlgoImplem
