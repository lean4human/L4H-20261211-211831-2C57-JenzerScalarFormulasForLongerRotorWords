import Mathlib

noncomputable def JenzerLongerWords.scalarProjection {V : Type} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (x : CliffordAlgebra q) : ℝ :=
  ExteriorAlgebra.algebraMapInv (CliffordAlgebra.equivExterior q x)

noncomputable def JenzerLongerWords.scalarFormula {k : ℕ}
    (c s : Fin k → ℝ) (fullScalar : ℝ) (word : List (Fin k × Bool)) : ℝ :=
  let positions : Finset (Fin word.length) := Finset.univ
  let index (j : Fin word.length) : Fin k := (word.get j).1
  let signedSine (j : Fin word.length) : ℝ :=
    if (word.get j).2 then -(s (index j)) else s (index j)
  ∑ selected ∈ positions.powerset,
    let count (i : Fin k) : ℕ := (selected.filter (fun j => index j = i)).card
    let inversions : ℕ :=
      ((selected ×ˢ selected).filter
        (fun pair => pair.1 < pair.2 ∧ index pair.2 < index pair.1)).card
    let oddSupport : Finset (Fin k) := Finset.univ.filter (fun i => count i % 2 = 1)
    let residualScalar : ℝ :=
      if oddSupport = ∅ then 1
      else if oddSupport = Finset.univ ∧ k % 2 = 1 then fullScalar else 0
    (-1 : ℝ) ^ (inversions + ∑ i : Fin k, count i / 2) *
      (∏ j ∈ selected, signedSine j) *
      (∏ j ∈ positions \ selected, c (index j)) * residualScalar

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V), q.Nondegenerate →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (B : Fin k → CliffordAlgebra q),
      (∀ i : Fin k, CliffordAlgebra.equivExterior q (B i) ∈
        ExteriorAlgebra.exteriorPower ℝ 2 V) →
      (∀ i : Fin k, B i ^ 2 = -1) →
      (∀ i j : Fin k, i ≠ j → B i * B j = -(B j * B i)) →
    ∀ (θ : Fin k → ℝ),
      let indices := List.finRange k
      let c : Fin k → ℝ := fun i => Real.cos (θ i / 2)
      let s : Fin k → ℝ := fun i => Real.sin (θ i / 2)
      let U : Fin k → CliffordAlgebra q :=
        fun i => algebraMap ℝ (CliffordAlgebra q) (c i) + s i • B i
      let P := (indices.map U).prod
      let Q := (indices.map (fun i => CliffordAlgebra.reverse (U i))).prod
      let Qinv := (indices.reverse.map U).prod
      let forward := indices.map (fun i => (i, false))
      let returning := indices.map (fun i => (i, true))
      let fullScalar := JenzerLongerWords.scalarProjection q (indices.map B).prod
      (∀ n : ℕ, JenzerLongerWords.scalarProjection q (P * Q ^ n) =
        JenzerLongerWords.scalarFormula c s fullScalar
          (forward ++ (List.replicate n returning).flatten)) ∧
      JenzerLongerWords.scalarProjection q (P * Q * P * Qinv) =
        JenzerLongerWords.scalarFormula c s fullScalar
          (forward ++ returning ++ forward ++ forward.reverse)
