import mathlib
import ThEqRiemann.P_NP.P_NP_CycleTransformation
import ThEqRiemann.P_NP.PvsNP
import ThEqRiemann.P_NP.P_NP_Definitions

/-! -/
namespace P_NP_Formalisation

open P_NP P_NP_Def


theorem P_eq_NP_iff_exists_cyclicPacketTransform :
    (∀ {α : Type} (L : DecisionProblem α), InClassP L ↔ InClassNP L) ↔
      Nonempty (∀ n : ℕ, CyclicPacketTransform n (effectiveExtractor.degreeBound n)) := by
  constructor
  · intro _h_p_eq_np
    -- Si P = NP, on peut décider la satisfaisabilité en temps polynomial et
    -- construire une instance équivalente à au plus un témoin.
    sorry
  · rintro ⟨τ⟩ α L
    exact Effective_cycleTransform_Standard_P_eq_NP τ L

open P_NP_CycleTransform in
theorem Effective_Standard_P_eq_NP
    {α : Type} (L : DecisionProblem α) :
    InClassP L ↔ InClassNP L :=
  P_eq_NP_iff_exists_cyclicPacketTransform.mpr
    exists_cyclicPacketTransform L




end P_NP_Formalisation
