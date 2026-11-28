import mathlib
import ThEqRiemann.P_NP.P_NP_Definitions
import ThEqRiemann.P_NP.PvsNP
/-! -/
namespace P_NP_CycleTransform

open P_NP_Def P_NP



lemma step1_solution_operator_characterization
    (n : ℕ) (F : InstanceSATPlus 2) (k : Fin (2 ^ n)) :
    (k ∈ solFinset 2 n F ↔ M0_SAT (evalSATPlus 2 n F) k k = 1) ∧
    (k ∈ solFinset 2 n F → ∀ m : ℕ, 1 ≤ m →
      ((T_F_SAT 2 n F) ^ m) k k = (k.val : ℂ) ^ m) := by
  constructor
  · simp only [solFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      M0_SAT, v_SAT, Matrix.diagonal_apply_eq]
    constructor
    · intro hk
      rw [ite_eq_left hk]
    · intro hM
      by_contra hk
      rw [ite_eq_right hk] at hM
      exact zero_ne_one hM
  · intro hk m hm
    have h_pow := (moment_SAT_compressed_identities 2 n 2 F m hm).1
    rw [h_pow]
    simp only [M_m_SAT, T_SAT, M0_SAT]
    rw [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    simp only [Pi.pow_apply, v_SAT]
    simp only [solFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [ite_eq_left hk, mul_one]


def fixAssignment (n : ℕ) (k : Fin (2 ^ n)) : InstanceSATPlus 2 :=
  match n with
  | 0 => [[(0, ⟨0, by decide⟩)]]
  | n + 1 => (List.range (n + 1)).map (fun i =>
      [(i, ⟨(k.val / 2 ^ i) % 2, Nat.mod_lt _ (by decide)⟩)])


def reducedInstance (n : ℕ) (F : InstanceSATPlus 2) : InstanceSATPlus 2 :=
  match (List.finRange (2 ^ n)).find? (fun k => evalSATPlus 2 n F k) with
  | some k₀ => fixAssignment n k₀
  | none => [[]]

def packetGenerators (n : ℕ) (F : InstanceSATPlus 2) : List (ZMod (2 ^ n)) :=
  match (List.finRange (2 ^ n)).find? (fun k => evalSATPlus 2 n F k) with
  | some k₀ => [((k₀ : ℕ) : ZMod (2 ^ n))]
  | none => []


lemma eq_of_bits_eq : ∀ (n a b : ℕ), a < 2 ^ n → b < 2 ^ n →
    (∀ i < n, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b
  | 0, a, b, ha, hb, _ => by
      simp only [pow_zero] at ha hb
      omega
  | n + 1, a, b, ha, hb, hbits => by
      have h0 : a % 2 = b % 2 := by
        have := hbits 0 (Nat.zero_lt_succ n)
        simpa only [pow_zero, Nat.div_one] using this
      have hdiv : a / 2 = b / 2 := by
        apply eq_of_bits_eq n (a / 2) (b / 2)
        · have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        · have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        · intro i hi
          have h := hbits (i + 1) (Nat.succ_lt_succ hi)
          have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
          exact h
      omega


lemma evalSATPlus_fixAssignment (n : ℕ) (k₀ k : Fin (2 ^ n)) :
    evalSATPlus 2 n (fixAssignment n k₀) k = true ↔ k = k₀ := by
  cases n with
  | zero =>
      have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
      have hk₀0 : k₀.val = 0 := Nat.lt_one_iff.mp k₀.isLt
      have hk : k = k₀ := Fin.ext (hk0.trans hk₀0.symm)
      simp [fixAssignment, evalSATPlus,
        evalClauseSATPlus, evalLitSATPlus, hk]
  | succ n =>
      constructor
      · intro h
        ext
        apply eq_of_bits_eq (n + 1) k.val k₀.val k.isLt k₀.isLt
        intro i hi
        have hmem : [(i, ⟨(k₀.val / 2 ^ i) % 2, Nat.mod_lt _ (by decide)⟩)] ∈
            fixAssignment (n + 1) k₀ :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
        have hc := List.all_eq_true.mp h _ hmem
        simpa only [evalClauseSATPlus, List.any_cons, List.any_nil, Bool.or_false,
          evalLitSATPlus, decide_eq_true_eq] using hc
      · intro hk
        subst hk
        rw [evalSATPlus, List.all_eq_true]
        intro c hc
        rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
        simp only [evalClauseSATPlus, List.any_cons, List.any_nil, Bool.or_false,
          evalLitSATPlus, decide_eq_true_eq]


lemma step2_packet_cover_and_soundness (n : ℕ) (F : InstanceSATPlus 2) :
    (∀ k : Fin (2 ^ n),
      evalSATPlus 2 n (reducedInstance n F) k = true →
        ∃ g ∈ packetGenerators n F, ((k : ℕ) : ZMod (2 ^ n)) ∈ AddSubgroup.zmultiples g) ∧
    (∀ k : Fin (2 ^ n),
      evalSATPlus 2 n (reducedInstance n F) k = true → evalSATPlus 2 n F k = true) ∧
    ((∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true) →
      (∃ k' : Fin (2 ^ n), evalSATPlus 2 n (reducedInstance n F) k' = true)) := by
  unfold reducedInstance packetGenerators
  cases hfind : (List.finRange (2 ^ n)).find? (fun k => evalSATPlus 2 n F k) with
  | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        simp [evalSATPlus, evalClauseSATPlus] at hk
      · intro k hk
        simp [evalSATPlus, evalClauseSATPlus] at hk
      · rintro ⟨k, hk⟩
        have hfalse := List.find?_eq_none.mp hfind k (List.mem_finRange k)
        exact absurd hk (by simp [hfalse])
  | some k₀ =>
      have hk₀ : evalSATPlus 2 n F k₀ = true := List.find?_some hfind
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have heq : k = k₀ := (evalSATPlus_fixAssignment n k₀ k).mp hk
        subst heq
        exact ⟨((k : ℕ) : ZMod (2 ^ n)), List.mem_singleton_self _, AddSubgroup.mem_zmultiples _⟩
      · intro k hk
        have heq : k = k₀ := (evalSATPlus_fixAssignment n k₀ k).mp hk
        subst heq
        exact hk₀
      · intro _
        exact ⟨k₀, (evalSATPlus_fixAssignment n k₀ k₀).mpr rfl⟩


lemma inputSizeSATPlus_fixAssignment (n : ℕ) (k₀ : Fin (2 ^ n)) :
    inputSizeSATPlus 2 n (fixAssignment n k₀) = if n = 0 then 1 else 2 * n := by
  cases n with
  | zero =>
      simp [inputSizeSATPlus, fixAssignment]
  | succ n =>
      have hmap : ((fixAssignment (n + 1) k₀).map List.length) =
          List.replicate (n + 1) 1 := by
        simp [fixAssignment, List.map_map, Function.comp_def, List.map_const']
      simp [inputSizeSATPlus, hmap]
      omega



lemma step3_degree_and_size_bounds (n : ℕ) (F : InstanceSATPlus 2) :
    inputSizeSATPlus 2 n (reducedInstance n F) ≤ 2 * inputSizeSATPlus 2 n F + 1 ∧
    (solFinset 2 n (reducedInstance n F)).card ≤
      effectiveExtractor.degreeBound n (reducedInstance n F) := by
  have hdeg : ∀ G : InstanceSATPlus 2,
      effectiveExtractor.degreeBound n G = inputSizeSATPlus 2 n G := fun _ => rfl
  rw [hdeg]
  unfold reducedInstance
  cases hfind : (List.finRange (2 ^ n)).find? (fun k => evalSATPlus 2 n F k) with
  | none =>
      constructor
      · simp only [inputSizeSATPlus, List.map_cons, List.map_nil, List.length_nil,
          List.sum_cons, List.sum_nil, add_zero]
        omega
      · have hempty : solFinset 2 n [[]] = ∅ := by
          ext k
          simp [solFinset, evalSATPlus, evalClauseSATPlus]
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
  | some k₀ =>
      have hsize := inputSizeSATPlus_fixAssignment n k₀
      constructor
      · rw [hsize]
        simp only [inputSizeSATPlus]
        split_ifs <;> omega
      · have hsing : solFinset 2 n (fixAssignment n k₀) = {k₀} := by
          ext k
          simp [solFinset, evalSATPlus_fixAssignment]
        rw [hsing, Finset.card_singleton, hsize]
        split_ifs <;> omega

lemma exists_cyclicPacketTransform :
    Nonempty (∀ n : ℕ, CyclicPacketTransform n
      (effectiveExtractor.degreeBound n)) := by
  refine ⟨fun n =>
    { T := reducedInstance n
      generators := packetGenerators n
      packet_cover := fun F k => (step2_packet_cover_and_soundness n F).1 k
      size_le := fun F => (step3_degree_and_size_bounds n F).1
      card_le_deg := fun F => (step3_degree_and_size_bounds n F).2
      sound := fun F k hk => (step2_packet_cover_and_soundness n F).2.1 k hk
      complete := fun F h_ex => (step2_packet_cover_and_soundness n F).2.2 h_ex
      roots_transfer := ?_ }⟩
  intro F p _hF k hk
  have hk_mem : k ∈ solFinset 2 n (reducedInstance n F) := by
    simp [solFinset, hk]
  rw [polyAssocieMod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hk_mem (by simp)

lemma complete_of_packet_cover (n : ℕ) (F : InstanceSATPlus 2)
    (h_cover : ∀ k : Fin (2 ^ n),
      k ∈ solFinset 2 n F →
        ∃ y ∈ solFinset 2 n (reducedInstance n F),
        ∃ g ∈ packetGenerators n F, ((k : ℕ) : ZMod (2 ^ n)) ∈ AddSubgroup.zmultiples g)
    (h_ex : ∃ k : Fin (2 ^ n), evalSATPlus 2 n F k = true) :
    ∃ y : Fin (2 ^ n), evalSATPlus 2 n (reducedInstance n F) y = true := by
  rcases h_ex with ⟨k, hk⟩
  have hk_mem : k ∈ solFinset 2 n F := by
    simp only [solFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk
  rcases h_cover k hk_mem with ⟨y, hy_mem, _g, _hg, _hmem⟩
  simp only [solFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
  exact ⟨y, hy_mem⟩


end P_NP_CycleTransform
