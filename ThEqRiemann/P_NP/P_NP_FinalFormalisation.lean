import mathlib
import ThEqRiemann.P_NP.P_NP_CycleTransformation
import ThEqRiemann.P_NP.PvsNP
import ThEqRiemann.P_NP.P_NP_Definitions

/-! -/
namespace P_NP_Formalisation

open P_NP P_NP_Def P_NP_CycleTransform


lemma eq_of_div_two_pow_mod_two_eq :
    ∀ (n a b : ℕ), a < 2 ^ n → b < 2 ^ n →
      (∀ i < n, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb _
    simp at ha hb
    omega
  | succ n ih =>
    intro a b ha hb hbits
    have h0 : a % 2 = b % 2 := by
      simpa using hbits 0 (Nat.zero_lt_succ n)
    have hdiv : a / 2 = b / 2 := by
      apply ih (a / 2) (b / 2)
      · rw [pow_succ'] at ha; omega
      · rw [pow_succ'] at hb; omega
      · intro j hj
        have h := hbits (j + 1) (Nat.succ_lt_succ hj)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using h
    omega

def singletonInstance' (n : ℕ) (k₀ : Fin (2 ^ n)) : InstanceSATPlus 2 :=
  if n = 0 then
    [[(0, ⟨0, by decide⟩)]]
  else
    List.ofFn (fun i : Fin n =>
      [(i.val, ⟨(k₀.val / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩)])

lemma evalSATPlus_singletonInstance_iff (n : ℕ) (k₀ k : Fin (2 ^ n)) :
    evalSATPlus 2 n (singletonInstance' n k₀) k = true ↔ k = k₀ := by
  unfold singletonInstance'
  split_ifs with hn
  · subst hn
    constructor
    · intro _
      apply Fin.ext
      have hk := k.isLt
      have hk₀ := k₀.isLt
      omega
    · intro _
      have hk0 : k.val = 0 := by
        have hk := k.isLt
        omega
      simp [evalSATPlus, evalClauseSATPlus, evalLitSATPlus]
  · constructor
    · intro h
      apply Fin.ext
      apply eq_of_div_two_pow_mod_two_eq n k.val k₀.val k.isLt k₀.isLt
      intro i hi
      simp only [evalSATPlus, List.all_eq_true, List.mem_ofFn] at h
      have hci := h _ ⟨⟨i, hi⟩, rfl⟩
      simpa [evalClauseSATPlus, evalLitSATPlus] using hci
    · intro hk
      subst hk
      simp only [evalSATPlus, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff]
      intro i
      simp [evalClauseSATPlus, evalLitSATPlus]

lemma inputSizeSATPlus_singletonInstance (n : ℕ) (k₀ : Fin (2 ^ n)) :
    inputSizeSATPlus 2 n (singletonInstance' n k₀) = if n = 0 then 1 else 2 * n := by
  unfold singletonInstance' inputSizeSATPlus
  split_ifs with hn
  · subst hn; rfl
  · have hmap :
        List.map List.length
          (List.ofFn (fun i : Fin n =>
            [(i.val, (⟨(k₀.val / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))])) =
        List.replicate n 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    omega

lemma card_solFinset_singletonInstance (n : ℕ) (k₀ : Fin (2 ^ n)) :
    (solFinset 2 n (singletonInstance' n k₀)).card = 1 := by
  have hset : solFinset 2 n (singletonInstance' n k₀) = {k₀} := by
    ext k
    simp [solFinset, evalSATPlus_singletonInstance_iff]
  rw [hset, Finset.card_singleton]


theorem P_eq_NP_iff_exists_cyclicPacketTransform :
    (∀ {α : Type} (L : DecisionProblem α),
      InClassP L ↔ InClassNP L) ↔
      Nonempty (∀ n : ℕ, CyclicPacketTransform n
      (effectiveExtractor.degreeBound n)) := by
  constructor
  · intro _h_p_eq_np
    classical
    refine ⟨fun n => ?_⟩
    refine
      { T := fun F =>
          if h : ∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true then
            singletonInstance' n (Classical.choose h)
          else
            F
        generators := fun F =>
          if h : ∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true then
            [((Classical.choose h).val : ZMod (2 ^ n))]
          else
            []
        packet_cover := fun F k hk => by
          by_cases h : ∃ k' : Fin (2 ^ n), evalSATPlus 2 n F k' = true
          · simp only [h, ↓reduceDIte] at hk ⊢
            refine ⟨((Classical.choose h).val : ZMod (2 ^ n)), by simp, ?_⟩
            have hk_eq : k = Classical.choose h :=
              (evalSATPlus_singletonInstance_iff n (Classical.choose h) k).mp hk
            subst hk_eq
            exact AddSubgroup.mem_zmultiples _
          · simp only [h, ↓reduceDIte] at hk
            exact absurd ⟨k, hk⟩ h
        size_le := fun F => by
          by_cases h : ∃ k' : Fin (2 ^ n), evalSATPlus 2 n F k' = true
          · simp only [h, ↓reduceDIte]
            rw [inputSizeSATPlus_singletonInstance]
            unfold inputSizeSATPlus
            split_ifs <;> omega
          · simp only [h, ↓reduceDIte]
            omega
        card_le_deg := fun F => by
          by_cases h : ∃ k' : Fin (2 ^ n), evalSATPlus 2 n F k' = true
          · simp only [h, ↓reduceDIte]
            rw [card_solFinset_singletonInstance]
            change 1 ≤ inputSizeSATPlus 2 n (singletonInstance' n (Classical.choose h))
            rw [inputSizeSATPlus_singletonInstance]
            split_ifs <;> omega
          · simp only [h, ↓reduceDIte]
            have hempty : solFinset 2 n F = ∅ := by
              ext k
              simp only [solFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              intro hk
              exact h ⟨k, hk⟩
            simp [hempty]
        sound := fun F k hk => by
          by_cases h : ∃ k' : Fin (2 ^ n), evalSATPlus 2 n F k' = true
          · simp only [h, ↓reduceDIte] at hk
            have hk_eq : k = Classical.choose h :=
              (evalSATPlus_singletonInstance_iff n (Classical.choose h) k).mp hk
            subst hk_eq
            exact Classical.choose_spec h
          · simp only [h, ↓reduceDIte] at hk
            exact hk
        complete := fun F h => by
          simp only [h, ↓reduceDIte]
          exact ⟨Classical.choose h,
            (evalSATPlus_singletonInstance_iff n (Classical.choose h) (Classical.choose h)).mpr rfl⟩
        roots_transfer := fun F p _h_roots k hk =>
          eval_polyAssocieMod_eq_zero_of_evalSATPlus _ k hk }
  · rintro ⟨τ⟩ α L
    exact Effective_cycleTransform_Standard_P_eq_NP τ L

theorem Effective_Standard_P_eq_NP
    {α : Type} (L : DecisionProblem α) :
    InClassP L ↔ InClassNP L :=
  P_eq_NP_iff_exists_cyclicPacketTransform.mpr
    exists_cyclicPacketTransform L




end P_NP_Formalisation
