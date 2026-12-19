import Target

private lemma reverse_of_mem_exteriorPower_two
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {b : CliffordAlgebra q}
    (hb : CliffordAlgebra.equivExterior q b ∈ ExteriorAlgebra.exteriorPower ℝ 2 V) :
    CliffordAlgebra.reverse b = -b := by
  have hmain : ∀ y ∈ ExteriorAlgebra.exteriorPower ℝ 2 V,
      CliffordAlgebra.reverse ((CliffordAlgebra.equivExterior q).symm y) =
        -((CliffordAlgebra.equivExterior q).symm y) := by
    intro y hy
    change y ∈ LinearMap.range (ExteriorAlgebra.ι ℝ : V →ₗ[ℝ] ExteriorAlgebra ℝ V) ^ 2 at hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x₁ hx₁ x₂ hx₂
      rcases hx₁ with ⟨u, rfl⟩
      rcases hx₂ with ⟨v, rfl⟩
      have hsymm : (CliffordAlgebra.equivExterior q).symm
          (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) =
          CliffordAlgebra.ι q u * CliffordAlgebra.ι q v -
            algebraMap ℝ (CliffordAlgebra q) (QuadraticMap.associated (R := ℝ) q u v) := by
        simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_symm,
          CliffordAlgebra.changeFormEquiv_apply, ExteriorAlgebra.ι]
        rw [CliffordAlgebra.changeForm_ι_mul_ι]
        have hneg : (-QuadraticMap.associated (R := ℝ) (-q)) u v =
            QuadraticMap.associated (R := ℝ) q u v := by
          simp [QuadraticMap.associated_apply]
        rw [hneg]
      rw [hsymm, map_sub, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse.commutes]
      have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) u v
      have hpolar : QuadraticMap.polar q u v = 2 * QuadraticMap.associated (R := ℝ) q u v := by
        simp only [QuadraticMap.associated_apply, QuadraticMap.polar]
        change q (u + v) - q u - q v = (2 : ℝ) * (⅟(2 : ℝ) * (q (u + v) - q u - q v))
        rw [← mul_assoc, mul_invOf_self, one_mul]
      rw [hpolar, map_mul, map_ofNat] at hswap
      have hvu : CliffordAlgebra.ι q v * CliffordAlgebra.ι q u =
          2 * algebraMap ℝ (CliffordAlgebra q) (QuadraticMap.associated (R := ℝ) q u v) -
            CliffordAlgebra.ι q u * CliffordAlgebra.ι q v := eq_sub_of_add_eq' hswap
      rw [hvu, two_mul]
      abel
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, neg_add]
  have h1 := hmain _ hb
  rw [LinearEquiv.symm_apply_apply] at h1
  exact h1

private lemma contractLeft_prod_of_ortho
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    (i : Fin d) (l : List (Fin d)) (hi : i ∉ l) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
      (QuadraticMap.associated (R := ℝ) (-q) (e i))
      ((l.map (fun j => ExteriorAlgebra.ι ℝ (e j))).prod) = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [List.map_cons, List.prod_cons, ExteriorAlgebra.ι]
    rw [CliffordAlgebra.contractLeft_ι_mul]
    have hzero : QuadraticMap.associated (R := ℝ) (-q) (e i) (e a) = 0 := by
      have ho : QuadraticMap.associated (R := ℝ) q (e i) (e a) = 0 := hortho hi.1
      simp only [QuadraticMap.associated_apply, neg_apply] at ho ⊢
      rw [show -q (e i + e a) - -q (e i) - -q (e a) = -(q (e i + e a) - q (e i) - q (e a)) by ring,
        smul_neg, ho, neg_zero]
    rw [hzero, zero_smul, ih hi.2, mul_zero, sub_zero]

private lemma equivExterior_prod_of_ortho
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    (l : List (Fin d)) (hnd : l.Nodup) :
    CliffordAlgebra.equivExterior q ((l.map (fun j => CliffordAlgebra.ι q (e j))).prod) =
      (l.map (fun j => ExteriorAlgebra.ι ℝ (e j))).prod := by
  induction l with
  | nil => simp [CliffordAlgebra.equivExterior]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons, CliffordAlgebra.equivExterior,
      CliffordAlgebra.changeFormEquiv_apply]
    rw [CliffordAlgebra.changeForm_ι_mul]
    have hih := ih hnd.2
    simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply] at hih
    rw [hih, contractLeft_prod_of_ortho q e hortho a tl hnd.1, sub_zero]

private lemma scalarProjection_prod_eq_zero_of_nonempty
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    (S : Finset (Fin d)) (hS : S.Nonempty) :
    JenzerLongerWords.scalarProjection q
      (((S.sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod) = 0 := by
  unfold JenzerLongerWords.scalarProjection
  rw [equivExterior_prod_of_ortho q e hortho _ (S.sort_nodup (· ≤ ·))]
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro h
    rcases hS with ⟨a, ha⟩
    have : a ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 ha
    rw [h] at this
    exact List.not_mem_nil this
  cases hlist : S.sort (· ≤ ·) with
  | nil => exact absurd hlist hne
  | cons a tl =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    have h0 : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℝ (e a)) = 0 := by
      simp [ExteriorAlgebra.algebraMapInv]
    rw [h0, zero_mul]

private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

private lemma ι_mul_cBasis_eq_smul
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    (i : Fin d) (S : Finset (Fin d)) :
    ∃ r : ℝ,
      CliffordAlgebra.ι q (e i) *
        (((S.sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod) =
      r • (((symmDiff {i} S).sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod := by
  have hanticomm : ∀ a b : Fin d, a ≠ b →
      CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b) =
        -(CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e a)) := by
    intro a b hab
    have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) (e a) (e b)
    have ho : QuadraticMap.associated (R := ℝ) q (e a) (e b) = 0 := hortho hab
    have hp : QuadraticMap.polar q (e a) (e b) = 0 := by
      have h2 : (2 : ℝ) * QuadraticMap.associated (R := ℝ) q (e a) (e b) = 0 := by
        rw [ho, mul_zero]
      simp only [QuadraticMap.associated_apply, QuadraticMap.polar] at h2 ⊢
      change (2 : ℝ) * (⅟(2 : ℝ) * _) = 0 at h2
      rw [← mul_assoc, mul_invOf_self, one_mul] at h2
      exact h2
    rw [hp, map_zero] at hswap
    exact eq_neg_of_add_eq_zero_left hswap
  have hlist : ∀ (l : List (Fin d)), l.Pairwise (· < ·) →
      ∃ r : ℝ, ∃ l' : List (Fin d), l'.Pairwise (· < ·) ∧
        (∀ x, x ∈ l' ↔ (x = i) ≠ (x ∈ l)) ∧
        CliffordAlgebra.ι q (e i) * (l.map (fun j => CliffordAlgebra.ι q (e j))).prod =
          r • (l'.map (fun j => CliffordAlgebra.ι q (e j))).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨1, [i], List.pairwise_singleton _ _, ?_, by simp⟩
      intro x; simp
    | cons a tl ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      rcases lt_trichotomy i a with hlt | rfl | hgt
      · refine ⟨1, i :: a :: tl, ?_, ?_, by simp⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, List.pairwise_cons.2 hpw⟩
          rcases List.mem_cons.1 hx with rfl | hxtl
          · exact hlt
          · exact lt_trans hlt (hpw.1 x hxtl)
        · intro x
          have hia : i ≠ a := ne_of_lt hlt
          have hitl : i ∉ tl := fun h => absurd (lt_trans hlt (hpw.1 i h)) (lt_irrefl i)
          by_cases hx : x = i
          · subst hx; simp [hia, hitl]
          · simp only [List.mem_cons, hx, false_or, ne_eq, eq_iff_iff, false_iff, not_not]
      · refine ⟨q (e i), tl, hpw.2, ?_, ?_⟩
        · intro x
          have hitl : i ∉ tl := fun h => absurd (hpw.1 i h) (lt_irrefl i)
          by_cases hx : x = i
          · subst hx; simp [hitl]
          · simp only [List.mem_cons, hx, false_or, ne_eq, eq_iff_iff, false_iff, not_not]
        · simp only [List.map_cons, List.prod_cons, ← mul_assoc, CliffordAlgebra.ι_sq_scalar,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      · rcases ih hpw.2 with ⟨r, tl', hpw', hmem', heq⟩
        refine ⟨-r, a :: tl', ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hpw'⟩
          have hxm := (hmem' x).1 hx
          by_cases hxi : x = i
          · subst hxi; exact hgt
          · exact hpw.1 x (by simpa [hxi] using hxm)
        · intro x
          by_cases hxa : x = a
          · subst hxa
            have hne : x ≠ i := ne_of_lt hgt
            have hxtl : x ∉ tl := fun h => absurd (hpw.1 x h) (lt_irrefl x)
            simp [hne, hxtl]
          · have h1 := hmem' x
            simp only [List.mem_cons, hxa, false_or, h1]
        · simp only [List.map_cons, List.prod_cons, ← mul_assoc]
          rw [hanticomm i a (ne_of_gt hgt), neg_mul, mul_assoc, heq, mul_smul_comm, ← neg_smul]
  rcases hlist (S.sort (· ≤ ·)) (finset_sort_pairwise_lt S) with ⟨r, l', hpw', hmem', heq⟩
  have hperm : l'.Perm ((symmDiff {i} S).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup (hpw'.imp ne_of_lt) ((symmDiff {i} S).sort_nodup (· ≤ ·))]
    intro x
    rw [hmem', Finset.mem_sort, Finset.mem_sort, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hxi : x = i <;> by_cases hxS : x ∈ S <;> simp [hxi, hxS]
  have hl'eq : l' = (symmDiff {i} S).sort (· ≤ ·) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hpw'.imp le_of_lt) ((symmDiff {i} S).pairwise_sort (· ≤ ·))
  rw [hl'eq] at heq
  exact ⟨r, heq⟩

private lemma cBasis_mul_cBasis_eq_smul
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    (S T : Finset (Fin d)) :
    ∃ r : ℝ,
      (((S.sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod) *
        (((T.sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod) =
      r • (((symmDiff S T).sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod := by
  have hgen : ∀ (l : List (Fin d)), l.Nodup → ∀ (T : Finset (Fin d)),
      ∃ r : ℝ,
        ((l.map (fun j => CliffordAlgebra.ι q (e j))).prod) *
          (((T.sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod) =
        r • (((symmDiff l.toFinset T).sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod := by
    intro l
    induction l with
    | nil =>
      intro _ T
      refine ⟨1, ?_⟩
      have hsd : symmDiff (∅ : Finset (Fin d)) T = T := by ext x; simp [Finset.mem_symmDiff]
      simp [hsd]
    | cons a tl ih =>
      intro hnd T
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 T with ⟨r₁, hr₁⟩
      rcases ι_mul_cBasis_eq_smul q e hortho a (symmDiff tl.toFinset T) with ⟨r₂, hr₂⟩
      refine ⟨r₁ * r₂, ?_⟩
      simp only [List.map_cons, List.prod_cons, mul_assoc]
      rw [hr₁, mul_smul_comm, hr₂, smul_smul]
      have hsd : symmDiff {a} (symmDiff tl.toFinset T) = symmDiff (a :: tl).toFinset T := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.toFinset_cons,
          Finset.mem_insert, List.mem_toFinset]
        by_cases hxa : x = a
        · subst hxa; simp [hnd.1]
        · simp [hxa]
      rw [hsd]
  rcases hgen (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·)) T with ⟨r, hr⟩
  have hto : (S.sort (· ≤ ·)).toFinset = S := by
    ext x; simp
  rw [hto] at hr
  exact ⟨r, hr⟩

private lemma scalarProjection_mul_comm
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V) (x y : CliffordAlgebra q) :
    JenzerLongerWords.scalarProjection q (x * y) =
      JenzerLongerWords.scalarProjection q (y * x) := by
  have hsymm : (QuadraticMap.associated (R := ℝ) q).IsSymm :=
    ⟨QuadraticMap.associated_isSymm ℝ q⟩
  obtain ⟨e, hortho⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  let cB : Finset (Fin (Module.finrank ℝ V)) → CliffordAlgebra q :=
    fun S => ((S.sort (· ≤ ·)).map (fun j => CliffordAlgebra.ι q (e j))).prod
  have hspan : ∀ z : CliffordAlgebra q, z ∈ Submodule.span ℝ (Set.range cB) := by
    intro z
    induction z using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ r ?_
      have h1 : (1 : CliffordAlgebra q) = cB ∅ := by simp [cB]
      rw [h1]
      exact Submodule.subset_span ⟨∅, rfl⟩
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | ι_mul a v ha =>
      rw [← e.sum_repr v, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨S, rfl⟩
        rcases ι_mul_cBasis_eq_smul q e hortho i S with ⟨r, hr⟩
        rw [hr]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨symmDiff {i} S, rfl⟩)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u w _ _ hu hw; rw [mul_add]; exact Submodule.add_mem _ hu hw
      · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  have hbasis : ∀ S T : Finset (Fin (Module.finrank ℝ V)),
      JenzerLongerWords.scalarProjection q (cB S * cB T) =
        JenzerLongerWords.scalarProjection q (cB T * cB S) := by
    intro S T
    by_cases hST : S = T
    · subst hST; rfl
    · have hne : (symmDiff S T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hST (symmDiff_eq_bot.1 h)
      rcases cBasis_mul_cBasis_eq_smul q e hortho S T with ⟨r₁, hr₁⟩
      rcases cBasis_mul_cBasis_eq_smul q e hortho T S with ⟨r₂, hr₂⟩
      rw [hr₁, hr₂, symmDiff_comm T S]
      simp only [JenzerLongerWords.scalarProjection, map_smul, smul_eq_mul]
      have h0 := scalarProjection_prod_eq_zero_of_nonempty q e hortho (symmDiff S T) hne
      unfold JenzerLongerWords.scalarProjection at h0
      rw [h0, mul_zero, mul_zero]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspan x)
  · rintro _ ⟨S, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspan y)
    · rintro _ ⟨T, rfl⟩; exact hbasis S T
    · simp [JenzerLongerWords.scalarProjection]
    · intro a b _ _ ha hb
      simp only [mul_add, add_mul, JenzerLongerWords.scalarProjection, map_add] at ha hb ⊢
      linarith
    · intro r a _ ha
      simp only [mul_smul_comm, smul_mul_assoc, JenzerLongerWords.scalarProjection, map_smul,
        smul_eq_mul] at ha ⊢
      rw [ha]
  · simp [JenzerLongerWords.scalarProjection]
  · intro a b _ _ ha hb
    simp only [mul_add, add_mul, JenzerLongerWords.scalarProjection, map_add] at ha hb ⊢
    linarith
  · intro r a _ ha
    simp only [mul_smul_comm, smul_mul_assoc, JenzerLongerWords.scalarProjection, map_smul,
      smul_eq_mul] at ha ⊢
    rw [ha]

private lemma B_comm_nodup_prod
    {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ} (B : Fin k → A)
    (hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i))
    (i₀ : Fin k) (l : List (Fin k)) (hnd : l.Nodup) :
    B i₀ * (l.map B).prod =
      ((-1 : ℝ) ^ (if i₀ ∈ l then l.length - 1 else l.length)) • ((l.map B).prod * B i₀) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hia : i₀ = a
    · subst hia
      have hih := ih hnd.2
      simp only [hnd.1, ↓reduceIte] at hih
      simp only [List.mem_cons, true_or, ↓reduceIte, List.length_cons, Nat.add_sub_cancel,
        List.map_cons, List.prod_cons, mul_assoc]
      rw [hih, mul_smul_comm]
    · have hih := ih hnd.2
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      rw [hanti i₀ a hia, neg_mul, mul_assoc, hih, mul_smul_comm, ← neg_smul, ← mul_assoc]
      by_cases hmem : i₀ ∈ tl
      · have hpos : 1 ≤ tl.length := List.length_pos_of_mem hmem
        simp only [List.mem_cons, hia, false_or, hmem, ↓reduceIte, List.length_cons]
        rw [show tl.length + 1 - 1 = (tl.length - 1) + 1 by omega, pow_succ]
        simp
      · simp only [List.mem_cons, hia, false_or, hmem, ↓reduceIte, List.length_cons, pow_succ]
        simp

private lemma scalarProjection_subsetProd_eq
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V) {k : ℕ} (B : Fin k → CliffordAlgebra q)
    (hsq : ∀ i : Fin k, B i ^ 2 = -1)
    (hanti : ∀ i j : Fin k, i ≠ j → B i * B j = -(B j * B i))
    (S : Finset (Fin k)) :
    JenzerLongerWords.scalarProjection q (((S.sort (· ≤ ·)).map B).prod) =
      if S = ∅ then 1
      else if S = Finset.univ ∧ k % 2 = 1 then
        JenzerLongerWords.scalarProjection q ((List.finRange k).map B).prod
      else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [JenzerLongerWords.scalarProjection, CliffordAlgebra.equivExterior]
  · simp only [hS, ↓reduceIte]
    by_cases hfull : S = Finset.univ ∧ k % 2 = 1
    · rcases hfull with ⟨rfl, hk⟩
      simp only [hk, and_self, ↓reduceIte]
      have hsort : (Finset.univ : Finset (Fin k)).sort (· ≤ ·) = List.finRange k := by
        apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          ((Finset.univ : Finset (Fin k)).pairwise_sort (· ≤ ·))
        · exact (List.pairwise_lt_finRange k).imp le_of_lt
        · rw [List.perm_ext_iff_of_nodup ((Finset.univ : Finset (Fin k)).sort_nodup (· ≤ ·))
            (List.nodup_finRange k)]
          intro x; simp
      rw [hsort]
    · simp only [hfull, ↓reduceIte]
      have hex : ∃ i₀ : Fin k,
          B i₀ * (((S.sort (· ≤ ·)).map B).prod) = -((((S.sort (· ≤ ·)).map B).prod) * B i₀) := by
        by_cases hpar : S.card % 2 = 0
        · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
          refine ⟨i₀, ?_⟩
          have hc := B_comm_nodup_prod B hanti i₀ (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
          have hmem : i₀ ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 hi₀
          simp only [hmem, ↓reduceIte, Finset.length_sort] at hc
          have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
          have hodd : Odd (S.card - 1) := by
            rw [Nat.odd_iff]; omega
          rw [hodd.neg_one_pow, neg_one_smul] at hc
          exact hc
        · have hne_univ : S ≠ Finset.univ := by
            intro huniv
            apply hfull
            refine ⟨huniv, ?_⟩
            rw [huniv, Finset.card_univ, Fintype.card_fin] at hpar
            omega
          have hnotall : ¬ ∀ i : Fin k, i ∈ S := by
            intro hall; apply hne_univ; ext x; simp [hall x]
          push Not at hnotall
          rcases hnotall with ⟨i₀, hi₀⟩
          refine ⟨i₀, ?_⟩
          have hc := B_comm_nodup_prod B hanti i₀ (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
          have hmem : i₀ ∉ S.sort (· ≤ ·) := by simpa using hi₀
          simp only [hmem, ↓reduceIte, Finset.length_sort] at hc
          have hodd : Odd S.card := by rw [Nat.odd_iff]; omega
          rw [hodd.neg_one_pow, neg_one_smul] at hc
          exact hc
      rcases hex with ⟨i₀, hi₀⟩
      set X := ((S.sort (· ≤ ·)).map B).prod
      have hsq' : B i₀ * B i₀ = -1 := by simpa [pow_two] using hsq i₀
      have hX : X = -(B i₀ * (B i₀ * X)) := by
        rw [← mul_assoc, hsq', neg_one_mul, neg_neg]
      have htr : JenzerLongerWords.scalarProjection q X =
          -JenzerLongerWords.scalarProjection q X := by
        conv_lhs => rw [hX]
        rw [JenzerLongerWords.scalarProjection, map_neg, map_neg]
        change -JenzerLongerWords.scalarProjection q (B i₀ * (B i₀ * X)) = _
        rw [scalarProjection_mul_comm q (B i₀) (B i₀ * X), hi₀, neg_mul, mul_assoc, hsq',
          mul_neg_one, neg_neg]
      linarith

private def listInversions {k : ℕ} : List (Fin k) → ℕ
  | [] => 0
  | a :: tl => (tl.filter (fun b => decide (b < a))).length + listInversions tl

private lemma B_mul_subsetProd
    {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ} (B : Fin k → A)
    (hsq : ∀ i : Fin k, B i ^ 2 = -1)
    (hanti : ∀ i j : Fin k, i ≠ j → B i * B j = -(B j * B i))
    (a : Fin k) (S : Finset (Fin k)) :
    B a * (((S.sort (· ≤ ·)).map B).prod) =
      ((-1 : ℝ) ^ ((S.filter (fun b => b < a)).card + (if a ∈ S then 1 else 0))) •
        (((symmDiff {a} S).sort (· ≤ ·)).map B).prod := by
  have hlist : ∀ (l : List (Fin k)), l.Pairwise (· < ·) →
      ∃ l' : List (Fin k), l'.Pairwise (· < ·) ∧
        (∀ x, x ∈ l' ↔ (x = a) ≠ (x ∈ l)) ∧
        B a * (l.map B).prod =
          ((-1 : ℝ) ^ ((l.filter (fun b => decide (b < a))).length +
            (if a ∈ l then 1 else 0))) • (l'.map B).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨[a], List.pairwise_singleton _ _, ?_, by simp⟩
      intro x; simp
    | cons b tl ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨a :: b :: tl, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, List.pairwise_cons.2 hpw⟩
          rcases List.mem_cons.1 hx with rfl | hxtl
          · exact hlt
          · exact lt_trans hlt (hpw.1 x hxtl)
        · intro x
          have hab : a ≠ b := ne_of_lt hlt
          have hatl : a ∉ tl := fun h => absurd (lt_trans hlt (hpw.1 a h)) (lt_irrefl a)
          by_cases hx : x = a
          · subst hx; simp [hab, hatl]
          · simp only [List.mem_cons, hx, false_or, ne_eq, eq_iff_iff, false_iff, not_not]
        · have hnotlt : ¬ (b < a) := not_lt_of_gt hlt
          have hflt : (tl.filter (fun x => decide (x < a))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx
            simp [not_lt_of_gt (lt_trans hlt (hpw.1 x hx))]
          have hatl : a ∉ tl := fun h => absurd (lt_trans hlt (hpw.1 a h)) (lt_irrefl a)
          simp [hnotlt, hflt, ne_of_lt hlt, hatl]
      · refine ⟨tl, hpw.2, ?_, ?_⟩
        · intro x
          have hatl : a ∉ tl := fun h => absurd (hpw.1 a h) (lt_irrefl a)
          by_cases hx : x = a
          · subst hx; simp [hatl]
          · simp only [List.mem_cons, hx, false_or, ne_eq, eq_iff_iff, false_iff, not_not]
        · have hflt : (tl.filter (fun x => decide (x < a))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx
            simp [not_lt_of_gt (hpw.1 x hx)]
          simp only [List.filter_cons, lt_self_iff_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, hflt, List.mem_cons, true_or, zero_add, pow_one, neg_one_smul,
            List.map_cons, List.prod_cons, ← mul_assoc]
          have hsq' : B a * B a = -1 := by simpa [pow_two] using hsq a
          rw [hsq', neg_one_mul]
      · rcases ih hpw.2 with ⟨tl', hpw', hmem', heq⟩
        refine ⟨b :: tl', ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hpw'⟩
          have hxm := (hmem' x).1 hx
          by_cases hxa : x = a
          · subst hxa; exact hgt
          · exact hpw.1 x (by simpa [hxa] using hxm)
        · intro x
          by_cases hxb : x = b
          · subst hxb
            have hne : x ≠ a := ne_of_lt hgt
            have hxtl : x ∉ tl := fun h => absurd (hpw.1 x h) (lt_irrefl x)
            simp [hne, hxtl]
          · have h1 := hmem' x
            simp only [List.mem_cons, hxb, false_or, h1]
        · simp only [List.map_cons, List.prod_cons, ← mul_assoc]
          rw [hanti a b (ne_of_gt hgt), neg_mul, mul_assoc, heq, mul_smul_comm, ← neg_smul]
          have hne : a ≠ b := ne_of_gt hgt
          simp only [List.filter_cons, hgt, decide_true, ↓reduceIte, List.length_cons,
            List.mem_cons, hne, false_or]
          rw [show (tl.filter (fun x => decide (x < a))).length + 1 + (if a ∈ tl then 1 else 0) =
            ((tl.filter (fun x => decide (x < a))).length + (if a ∈ tl then 1 else 0)) + 1 by omega,
            pow_succ]
          simp
  rcases hlist (S.sort (· ≤ ·)) (finset_sort_pairwise_lt S) with ⟨l', hpw', hmem', heq⟩
  have hperm : l'.Perm ((symmDiff {a} S).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup (hpw'.imp ne_of_lt) ((symmDiff {a} S).sort_nodup (· ≤ ·))]
    intro x
    rw [hmem', Finset.mem_sort, Finset.mem_sort, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hxa : x = a <;> by_cases hxS : x ∈ S <;> simp [hxa, hxS]
  have hl'eq : l' = (symmDiff {a} S).sort (· ≤ ·) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hpw'.imp le_of_lt) ((symmDiff {a} S).pairwise_sort (· ≤ ·))
  rw [hl'eq] at heq
  have hflt_eq : ((S.sort (· ≤ ·)).filter (fun b => decide (b < a))).length =
      (S.filter (fun b => b < a)).card := by
    have hnd : ((S.sort (· ≤ ·)).filter (fun b => decide (b < a))).Nodup :=
      (S.sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp
  have hmem_eq : (a ∈ S.sort (· ≤ ·)) ↔ a ∈ S := Finset.mem_sort (· ≤ ·)
  simp only [hflt_eq, hmem_eq] at heq
  exact heq

private lemma neg_one_pow_eq_of_mod_two {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : ℝ) ^ m = (-1 : ℝ) ^ n := by
  rcases Nat.even_or_odd m with hm | hm
  · have hn : Even n := by rw [Nat.even_iff]; rw [Nat.even_iff] at hm; omega
    rw [hm.neg_one_pow, hn.neg_one_pow]
  · have hn : Odd n := by rw [Nat.odd_iff]; rw [Nat.odd_iff] at hm; omega
    rw [hm.neg_one_pow, hn.neg_one_pow]

private lemma list_B_prod_eq
    {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ} (B : Fin k → A)
    (hsq : ∀ i : Fin k, B i ^ 2 = -1)
    (hanti : ∀ i j : Fin k, i ≠ j → B i * B j = -(B j * B i))
    (l : List (Fin k)) :
    (l.map B).prod =
      ((-1 : ℝ) ^ (listInversions l + ∑ i : Fin k, l.count i / 2)) •
        (((Finset.univ.filter (fun i : Fin k => l.count i % 2 = 1)).sort (· ≤ ·)).map B).prod := by
  induction l with
  | nil => simp [listInversions]
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, mul_smul_comm, B_mul_subsetProd B hsq hanti a _, smul_smul]
    set S := Finset.univ.filter (fun i : Fin k => tl.count i % 2 = 1)
    have hsd : symmDiff {a} S = Finset.univ.filter (fun i : Fin k => (a :: tl).count i % 2 = 1) := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, S, List.count_cons]
      by_cases hxa : x = a
      · subst hxa; simp; omega
      · simp [beq_iff_eq, Ne.symm hxa, hxa]
    rw [hsd]
    congr 1
    rw [← pow_add]
    apply neg_one_pow_eq_of_mod_two
    have hflt_mod : (tl.filter (fun b => decide (b < a))).length % 2 =
        (S.filter (fun b => b < a)).card % 2 := by
      have hsum : (tl.filter (fun b => decide (b < a))).length =
          ∑ b ∈ Finset.univ.filter (fun b : Fin k => b < a), tl.count b := by
        clear ih hsd
        induction tl with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.filter_cons, List.count_cons]
          by_cases hxa : x < a
          · simp only [hxa, decide_true, ↓reduceIte, List.length_cons, ihxs]
            rw [Finset.sum_add_distrib]
            have hxmem : x ∈ Finset.univ.filter (fun b : Fin k => b < a) := by simp [hxa]
            have h1 : (∑ b ∈ Finset.univ.filter (fun b : Fin k => b < a),
                if (x == b) = true then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro b _ hbx; simp [beq_iff_eq, Ne.symm hbx]
              · intro hx; exact absurd hxmem hx
            rw [h1]
          · simp only [hxa, decide_false, Bool.false_eq_true, ↓reduceIte, ihxs]
            rw [Finset.sum_add_distrib]
            have h0 : (∑ b ∈ Finset.univ.filter (fun b : Fin k => b < a),
                if (x == b) = true then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              have hne : x ≠ b := fun h => hxa (h ▸ hb)
              simp [beq_iff_eq, hne]
            rw [h0, add_zero]
      have hcard : (S.filter (fun b => b < a)).card =
          ∑ b ∈ Finset.univ.filter (fun b : Fin k => b < a), tl.count b % 2 := by
        have h1 : S.filter (fun b => b < a) =
            (Finset.univ.filter (fun b : Fin k => b < a)).filter (fun b => tl.count b % 2 = 1) := by
          ext x; simp [S, and_comm]
        rw [h1, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro b _
        rcases Nat.mod_two_eq_zero_or_one (tl.count b) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum, hcard]
      rw [Finset.sum_nat_mod]
    have hdiv_sum : (∑ i : Fin k, (a :: tl).count i / 2) =
        (∑ i : Fin k, tl.count i / 2) + (if a ∈ S then 1 else 0) := by
      have hstep : ∀ i : Fin k, (a :: tl).count i / 2 =
          tl.count i / 2 + (if i = a ∧ tl.count i % 2 = 1 then 1 else 0) := by
        intro i
        rw [List.count_cons]
        by_cases hia : i = a
        · subst hia
          rcases Nat.even_or_odd (tl.count i) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have h0 : (m + m) % 2 = 0 := by omega
            simp [hm, h0]; omega
          · have h1 : (2 * m + 1) % 2 = 1 := by omega
            simp [hm, h1]; omega
        · simp [beq_iff_eq, Ne.symm hia, hia]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp [S]
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp only [listInversions, hdiv_sum]
    omega

private lemma prod_ofFn_add_smul
    {A : Type*} [Ring A] [Algebra ℝ A] {n : ℕ}
    (α β : Fin n → ℝ) (X : Fin n → A) :
    (List.ofFn (fun j : Fin n => algebraMap ℝ A (α j) + β j • X j)).prod =
      ∑ selected ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((∏ j ∈ selected, β j) * (∏ j ∈ Finset.univ \ selected, α j)) •
          ((selected.sort (· ≤ ·)).map X).prod := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons,
      ih (fun j => α j.succ) (fun j => β j.succ) (fun j => X j.succ)]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    have hleft :
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          algebraMap ℝ A (α 0) *
            (((∏ j ∈ s, β j.succ) * ∏ j ∈ Finset.univ \ s, α j.succ) •
              ((s.sort (· ≤ ·)).map (fun j => X j.succ)).prod) =
        ∑ selected ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun S => (0 : Fin (m + 1)) ∉ S)),
          ((∏ j ∈ selected, β j) * (∏ j ∈ Finset.univ \ selected, α j)) •
            ((selected.sort (· ≤ ·)).map X).prod := by
      refine Finset.sum_bij (fun s _ => s.map ⟨Fin.succ, Fin.succ_injective m⟩) ?_ ?_ ?_ ?_
      · intro s _
        simp
      · intro s₁ _ s₂ _ h
        exact Finset.map_injective _ h
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
        refine ⟨S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective m h), Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
        ext x
        cases x using Fin.cases with
        | zero => simp [hS]
        | succ j => simp; exact Finset.mem_preimage
      · intro s _
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
        have hsort : ((s.map ⟨Fin.succ, Fin.succ_injective m⟩).sort (· ≤ ·)) =
            (s.sort (· ≤ ·)).map Fin.succ := by
          apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
            ((s.map ⟨Fin.succ, Fin.succ_injective m⟩).pairwise_sort (· ≤ ·))
          · exact (s.pairwise_sort (· ≤ ·)).map Fin.succ (fun _ _ h => Fin.succ_le_succ_iff.2 h)
          · rw [List.perm_ext_iff_of_nodup ((s.map _).sort_nodup (· ≤ ·))
              ((s.sort_nodup (· ≤ ·)).map (Fin.succ_injective m))]
            intro x
            cases x using Fin.cases with
            | zero => simp
            | succ j => simp
        rw [hsort, List.map_map]
        congr 1
        rw [Finset.prod_map]
        have hsdiff : Finset.univ \ (s.map ⟨Fin.succ, Fin.succ_injective m⟩) =
            insert (0 : Fin (m + 1)) ((Finset.univ \ s).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j => simp
        rw [hsdiff, Finset.prod_insert (by simp), Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk]
        ring
    have hright :
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (β 0 • X 0) *
            (((∏ j ∈ s, β j.succ) * ∏ j ∈ Finset.univ \ s, α j.succ) •
              ((s.sort (· ≤ ·)).map (fun j => X j.succ)).prod) =
        ∑ selected ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun S => (0 : Fin (m + 1)) ∈ S)),
          ((∏ j ∈ selected, β j) * (∏ j ∈ Finset.univ \ selected, α j)) •
            ((selected.sort (· ≤ ·)).map X).prod := by
      refine Finset.sum_bij (fun s _ => insert 0 (s.map ⟨Fin.succ, Fin.succ_injective m⟩)) ?_ ?_ ?_ ?_
      · intro s _
        simp
      · intro s₁ _ s₂ _ h
        ext j
        have hj := Finset.ext_iff.1 h j.succ
        simpa using hj
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
        refine ⟨S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective m h), Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
        ext x
        cases x using Fin.cases with
        | zero => simp [hS]
        | succ j => simp; exact Finset.mem_preimage
      · intro s _
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have hsort : ((insert (0 : Fin (m + 1)) (s.map ⟨Fin.succ, Fin.succ_injective m⟩)).sort (· ≤ ·)) =
            0 :: (s.sort (· ≤ ·)).map Fin.succ := by
          apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
            ((insert (0 : Fin (m + 1)) (s.map _)).pairwise_sort (· ≤ ·))
          · rw [List.pairwise_cons]
            refine ⟨fun x _ => Fin.zero_le x,
              (s.pairwise_sort (· ≤ ·)).map Fin.succ (fun _ _ h => Fin.succ_le_succ_iff.2 h)⟩
          · rw [List.perm_ext_iff_of_nodup ((insert 0 (s.map _)).sort_nodup (· ≤ ·))
              (List.nodup_cons.2 ⟨by simp, (s.sort_nodup (· ≤ ·)).map (Fin.succ_injective m)⟩)]
            intro x
            cases x using Fin.cases with
            | zero => simp
            | succ j => simp
        rw [hsort, List.map_cons, List.prod_cons, List.map_map]
        congr 1
        rw [Finset.prod_insert (by simp), Finset.prod_map]
        have hsdiff : Finset.univ \ (insert (0 : Fin (m + 1)) (s.map ⟨Fin.succ, Fin.succ_injective m⟩)) =
            (Finset.univ \ s).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j => simp
        rw [hsdiff, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk]
        ring
    rw [hleft, hright, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma listInversions_map_sort_eq
    {n k : ℕ} (selected : Finset (Fin n)) (index : Fin n → Fin k) :
    listInversions ((selected.sort (· ≤ ·)).map index) =
      ((selected ×ˢ selected).filter
        (fun pair => pair.1 < pair.2 ∧ index pair.2 < index pair.1)).card := by
  have hgen : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      listInversions (l.map index) =
        ((l.toFinset ×ˢ l.toFinset).filter
          (fun pair => pair.1 < pair.2 ∧ index pair.2 < index pair.1)).card := by
    intro l
    induction l with
    | nil => simp [listInversions]
    | cons a tl ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, listInversions, ih hpw.2, List.toFinset_cons]
      have hnd : tl.Nodup := hpw.2.imp ne_of_lt
      have hatl : a ∉ tl.toFinset := by
        simp only [List.mem_toFinset]
        intro h; exact absurd (hpw.1 a h) (lt_irrefl a)
      have hpart :
          ((insert a tl.toFinset ×ˢ insert a tl.toFinset).filter
            (fun pair => pair.1 < pair.2 ∧ index pair.2 < index pair.1)) =
          ((tl.toFinset.filter (fun b => index b < index a)).map
            ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
          ((tl.toFinset ×ˢ tl.toFinset).filter
            (fun pair => pair.1 < pair.2 ∧ index pair.2 < index pair.1)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
          Finset.mem_map, List.mem_toFinset]
        constructor
        · rintro ⟨⟨hx, hy⟩, hlt, hidx⟩
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd hlt (lt_irrefl _)
          · exact Or.inl ⟨y, ⟨hy, hidx⟩, rfl⟩
          · exact absurd (lt_trans hlt (hpw.1 x hx)) (lt_irrefl _)
          · exact Or.inr ⟨⟨hx, hy⟩, hlt, hidx⟩
        · rintro (⟨b, ⟨hb, hidx⟩, h⟩ | ⟨⟨hx, hy⟩, hlt, hidx⟩)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hpw.1 b hb, hidx⟩
          · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hlt, hidx⟩
      have hdisj : Disjoint
          ((tl.toFinset.filter (fun b => index b < index a)).map
            ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩)
          ((tl.toFinset ×ˢ tl.toFinset).filter
            (fun pair => pair.1 < pair.2 ∧ index pair.2 < index pair.1)) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter] at h1
        simp only [Finset.mem_filter, Finset.mem_product] at h2
        rcases h1 with ⟨b, _, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact hatl h2.1.1
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      congr 1
      rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext b
      simp
  have h := hgen (selected.sort (· ≤ ·)) (finset_sort_pairwise_lt selected)
  have hto : (selected.sort (· ≤ ·)).toFinset = selected := by ext x; simp
  rw [hto] at h
  exact h

private lemma list_count_map_sort_eq
    {n k : ℕ} (selected : Finset (Fin n)) (index : Fin n → Fin k) (i : Fin k) :
    ((selected.sort (· ≤ ·)).map index).count i =
      (selected.filter (fun j => index j = i)).card := by
  have hnd : (selected.sort (· ≤ ·)).Nodup := selected.sort_nodup (· ≤ ·)
  rw [List.count_eq_length_filter, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext j
  simp [beq_iff_eq]

private lemma scalarProjection_wordProd_eq
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V) {k : ℕ} (B : Fin k → CliffordAlgebra q)
    (hsq : ∀ i : Fin k, B i ^ 2 = -1)
    (hanti : ∀ i j : Fin k, i ≠ j → B i * B j = -(B j * B i))
    (c s : Fin k → ℝ) (word : List (Fin k × Bool)) :
    JenzerLongerWords.scalarProjection q
      ((word.map (fun p => algebraMap ℝ (CliffordAlgebra q) (c p.1) +
        (if p.2 then -(s p.1) else s p.1) • B p.1)).prod) =
      JenzerLongerWords.scalarFormula c s
        (JenzerLongerWords.scalarProjection q ((List.finRange k).map B).prod) word := by
  let idx : Fin word.length → Fin k := fun j => (word.get j).1
  let ss : Fin word.length → ℝ := fun j => if (word.get j).2 then -(s (idx j)) else s (idx j)
  have hmap : word.map (fun p => algebraMap ℝ (CliffordAlgebra q) (c p.1) +
      (if p.2 then -(s p.1) else s p.1) • B p.1) =
      List.ofFn (fun j : Fin word.length =>
        algebraMap ℝ (CliffordAlgebra q) (c (idx j)) + ss j • B (idx j)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [idx, ss]
  rw [hmap, prod_ofFn_add_smul (fun j => c (idx j)) ss (fun j => B (idx j))]
  unfold JenzerLongerWords.scalarFormula
  simp only [JenzerLongerWords.scalarProjection, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro selected _
  have hBmap : ((selected.sort (· ≤ ·)).map (fun j => B (idx j))) =
      (((selected.sort (· ≤ ·)).map idx).map B) := by
    rw [List.map_map]; rfl
  rw [hBmap, list_B_prod_eq B hsq hanti]
  simp only [map_smul, smul_eq_mul]
  have hsc := scalarProjection_subsetProd_eq q B hsq hanti
    (Finset.univ.filter (fun i : Fin k => ((selected.sort (· ≤ ·)).map idx).count i % 2 = 1))
  unfold JenzerLongerWords.scalarProjection at hsc
  rw [hsc]
  simp only [listInversions_map_sort_eq, list_count_map_sort_eq]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ _ q _ k _ B hBgrade hBsq hBanti θ
  dsimp only
  set indices := List.finRange k
  set c : Fin k → ℝ := fun i => Real.cos (θ i / 2)
  set s : Fin k → ℝ := fun i => Real.sin (θ i / 2)
  set U : Fin k → CliffordAlgebra q :=
    fun i => algebraMap ℝ (CliffordAlgebra q) (c i) + s i • B i
  set P := (indices.map U).prod
  set Q := (indices.map (fun i => CliffordAlgebra.reverse (U i))).prod
  set Qinv := (indices.reverse.map U).prod
  set forward := indices.map (fun i => (i, false))
  set returning := indices.map (fun i => (i, true))
  have hrevU : ∀ i : Fin k, CliffordAlgebra.reverse (U i) =
      algebraMap ℝ (CliffordAlgebra q) (c i) + (-(s i)) • B i := by
    intro i
    simp only [U, map_add, CliffordAlgebra.reverse.commutes, map_smul,
      reverse_of_mem_exteriorPower_two q (hBgrade i), smul_neg, neg_smul]
  have hfwd : (forward.map (fun p => algebraMap ℝ (CliffordAlgebra q) (c p.1) +
      (if p.2 then -(s p.1) else s p.1) • B p.1)).prod = P := by
    simp [forward, P, U, List.map_map, Function.comp_def]
  have hret : (returning.map (fun p => algebraMap ℝ (CliffordAlgebra q) (c p.1) +
      (if p.2 then -(s p.1) else s p.1) • B p.1)).prod = Q := by
    simp only [returning, Q, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact (hrevU i).symm
  have hrevfwd : (forward.reverse.map (fun p => algebraMap ℝ (CliffordAlgebra q) (c p.1) +
      (if p.2 then -(s p.1) else s p.1) • B p.1)).prod = Qinv := by
    simp [forward, Qinv, U, List.map_reverse, List.map_map, Function.comp_def]
  constructor
  · intro n
    rw [← scalarProjection_wordProd_eq q B hBsq hBanti c s]
    congr 1
    rw [List.map_append, List.prod_append, hfwd]
    congr 1
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, hret,
        ← ih, pow_succ']
  · rw [← scalarProjection_wordProd_eq q B hBsq hBanti c s]
    congr 1
    simp only [List.map_append, List.prod_append, hfwd, hret, hrevfwd, mul_assoc]
