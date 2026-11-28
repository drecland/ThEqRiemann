import mathlib
import ThEqRiemann.P_NP.P_NP_Definitions
import ThEqRiemann.P_NP.PvsNP
/-! -/
namespace P_NP_CycleTransform

open P_NP_Def P_NP



/-
Pour démontrer ce résultat, l'idée est de venir regrouper les solutions
de l'instance SAT cherché par famille en utilisant l'opérateur T sous
jacent à la matrice dont le spectre est l'ensemble des solutions
de l'instance, on a fait des résultats similaire dans PvsNP,

ici la façon de procéder est similaire, il faut procéder de la
manière suivante:

1: On viens caractériser les solutions via la fonction T sous jacente
par ce qui précède

2: on montre que la représentation par famille reviens simplement à
regrouper les solutions par rapport à des puissances de combinaisons de T

3: On obtient alors une caractérisation par rapport à T des solutions,
et de part la nature de T en tant qu'endomorphisme, et surtout
sur un corps fini, on obtient alors
que le nombre de solutions après regroupement est inférieurs à au nombre
de façon de composé T et de le sommé avec lui même pour l'obtention des
solutions modulo la taille du corps obtenue (on peut ici faire beaucoup
mieux avec cette méthode), ce qui donne donc l'existance par définition
d'un CyclicPacketTransform recherché. (voir ce qui est noté dans
partSat pour plus de détails)
-/
lemma exists_cyclicPacketTransform :
    Nonempty (∀ n : ℕ, CyclicPacketTransform n
      (effectiveExtractor.degreeBound n)) := by
  sorry





end P_NP_CycleTransform
