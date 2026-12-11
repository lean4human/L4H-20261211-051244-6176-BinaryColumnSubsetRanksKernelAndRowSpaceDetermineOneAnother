import Target

open Matrix

private abbrev F := ZMod 2

variable {k n : ℕ}

private def extendVector (S : Finset (Fin n)) (u : S → F) (i : Fin n) : F :=
  if h : i ∈ S then u ⟨i, h⟩ else 0

private lemma restricted_apply (B : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) (u : S → F) :
    (KL.cols B S).mulVecLin u = B.mulVecLin (extendVector S u) := by
  classical
  funext j
  change (∑ i : S, B j i.val * u i) =
    ∑ i : Fin n, B j i * extendVector S u i
  calc
    (∑ i : S, B j i.val * u i) = ∑ i ∈ S, B j i * extendVector S u i := by
      rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro i _
      simp [extendVector, i.property]
    _ = ∑ i : Fin n, B j i * extendVector S u i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [extendVector, hi]

private lemma rank_eq_iff_ker_finrank_eq (B C : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    (KL.cols B S).rank = (KL.cols C S).rank ↔
      Module.finrank F (KL.cols B S).mulVecLin.ker =
        Module.finrank F (KL.cols C S).mulVecLin.ker := by
  have hb := (KL.cols B S).mulVecLin.finrank_range_add_finrank_ker
  have hc := (KL.cols C S).mulVecLin.finrank_range_add_finrank_ker
  change (KL.cols B S).rank + Module.finrank F (KL.cols B S).mulVecLin.ker =
    Module.finrank F (S → F) at hb
  change (KL.cols C S).rank + Module.finrank F (KL.cols C S).mulVecLin.ker =
    Module.finrank F (S → F) at hc
  omega

private lemma rowSpan_orthogonal_eq_ker (B : Matrix (Fin k) (Fin n) F) :
    Submodule.orthogonalBilin (dotProductBilin F F)
      (Submodule.span F (Set.range B)) = B.mulVecLin.ker := by
  ext v
  rw [Submodule.mem_orthogonalBilin_span, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact h ⟨i, rfl⟩
  · intro h x hx
    rcases hx with ⟨i, rfl⟩
    exact congrFun h i

private def indicator (T : Finset (Fin n)) (i : Fin n) : F :=
  if i ∈ T then 1 else 0

private def relations (B : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  S.powerset.filter (fun T => B.mulVecLin (indicator T) = 0)

private lemma binary_nonzero (x : F) (hx : x ≠ 0) : x = 1 := by
  have hv : x.val < 2 := x.val_lt
  have hcast := ZMod.natCast_zmod_val x
  have hval : x.val = 1 := by
    by_contra h
    have hzero : x.val = 0 := by omega
    rw [hzero, Nat.cast_zero] at hcast
    exact hx hcast.symm
  rw [hval, Nat.cast_one] at hcast
  exact hcast.symm

private lemma extend_indicator {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    extendVector S (fun i : S => indicator T i.val) = indicator T := by
  funext i
  by_cases hi : i ∈ S
  · simp [extendVector, hi]
  · have hTi : i ∉ T := fun h => hi (hTS h)
    simp [extendVector, hi, indicator, hTi]

private lemma restricted_indicator (S : Finset (Fin n)) (u : S → F) :
    (fun i : S => indicator (S.filter fun j => extendVector S u j ≠ 0) i.val) = u := by
  funext i
  have hi : i.val ∈ S := i.property
  by_cases hzero : u i = 0
  · simp [indicator, extendVector, hi, hzero]
  · simp [indicator, extendVector, hi, binary_nonzero _ hzero]

private def supportEquiv (B : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    ↥(relations B S) ≃ ↥((KL.cols B S).mulVecLin.ker) where
  toFun T := ⟨fun i => indicator T.val i.val, by
    have hT : T.val ⊆ S ∧ B.mulVecLin (indicator T.val) = 0 := by
      simpa only [relations, Finset.mem_filter, Finset.mem_powerset] using T.property
    rw [LinearMap.mem_ker, restricted_apply, extend_indicator hT.1, hT.2]⟩
  invFun u := ⟨S.filter (fun i => extendVector S u.val i ≠ 0), by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hs := extend_indicator
      (S := S) (T := S.filter fun i => extendVector S u.val i ≠ 0) (Finset.filter_subset _ _)
    rw [restricted_indicator] at hs
    rw [← hs, ← restricted_apply]
    exact LinearMap.mem_ker.mp u.property⟩
  left_inv T := by
    apply Subtype.ext
    have hTS : T.val ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp T.property).1
    change S.filter (fun i => extendVector S (fun j : S => indicator T.val j.val) i ≠ 0) = T.val
    rw [extend_indicator hTS]
    ext i
    by_cases hi : i ∈ T.val
    · simp [indicator, hi, hTS hi]
    · simp [indicator, hi]
  right_inv u := Subtype.ext (restricted_indicator S u.val)

private lemma relations_card (B : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    (relations B S).card = 2 ^ Module.finrank F (KL.cols B S).mulVecLin.ker := by
  classical
  let _ := Fintype.ofFinite ↥((KL.cols B S).mulVecLin.ker)
  rw [← Fintype.card_coe, Fintype.card_congr (supportEquiv B S),
    Module.card_eq_pow_finrank (K := F)]
  exact congrArg (fun q : ℕ => q ^ Module.finrank F (KL.cols B S).mulVecLin.ker)
    (ZMod.card 2)

private lemma indicators_in_kernel_iff (B C : Matrix (Fin k) (Fin n) F)
    (hranks : ∀ S, (KL.cols B S).rank = (KL.cols C S).rank)
    (S : Finset (Fin n)) :
    B.mulVecLin (indicator S) = 0 ↔ C.mulVecLin (indicator S) = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    classical
    have hcards : (relations B S).card = (relations C S).card := by
      rw [relations_card, relations_card, (rank_eq_iff_ker_finrank_eq B C S).mp (hranks S)]
    have herase : (relations B S).erase S = (relations C S).erase S := by
      ext T
      simp only [Finset.mem_erase, relations, Finset.mem_filter, Finset.mem_powerset]
      constructor <;> rintro ⟨hne, hsub, hk⟩
      · exact ⟨hne, hsub, (ih T (ssubset_of_subset_of_ne hsub hne)).mp hk⟩
      · exact ⟨hne, hsub, (ih T (ssubset_of_subset_of_ne hsub hne)).mpr hk⟩
    have hmem (D : Matrix (Fin k) (Fin n) F) :
        S ∈ relations D S ↔ D.mulVecLin (indicator S) = 0 := by
      simp only [relations, Finset.mem_filter, Finset.mem_powerset, Finset.Subset.refl, true_and]
    rw [← hmem B, ← hmem C]
    by_cases hB : S ∈ relations B S <;> by_cases hC : S ∈ relations C S
    · simp [hB, hC]
    · have hh := Finset.card_erase_add_one hB
      rw [herase, Finset.erase_eq_of_notMem hC] at hh
      omega
    · have hh := Finset.card_erase_add_one hC
      rw [← herase, Finset.erase_eq_of_notMem hB] at hh
      omega
    · simp [hB, hC]

private lemma kernel_eq_of_ranks_eq (B C : Matrix (Fin k) (Fin n) F)
    (hranks : ∀ S, (KL.cols B S).rank = (KL.cols C S).rank) :
    B.mulVecLin.ker = C.mulVecLin.ker := by
  ext v
  let S : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0
  have h : indicator S = v := by
    funext i
    by_cases hz : v i = 0
    · simp [indicator, S, hz]
    · simp [indicator, S, binary_nonzero _ hz]
  simpa only [LinearMap.mem_ker, h] using indicators_in_kernel_iff B C hranks S

private lemma ranks_eq_of_kernel_eq (B C : Matrix (Fin k) (Fin n) F)
    (hker : B.mulVecLin.ker = C.mulVecLin.ker) (S : Finset (Fin n)) :
    (KL.cols B S).rank = (KL.cols C S).rank := by
  have hlocal : (KL.cols B S).mulVecLin.ker =
      (KL.cols C S).mulVecLin.ker := by
    ext u
    simp only [LinearMap.mem_ker, restricted_apply]
    simpa only [LinearMap.mem_ker] using
      (show extendVector S u ∈ B.mulVecLin.ker ↔ extendVector S u ∈ C.mulVecLin.ker by rw [hker])
  exact (rank_eq_iff_ker_finrank_eq B C S).mpr (by rw [hlocal])

private lemma row_eq_iff_kernel_eq (B C : Matrix (Fin k) (Fin n) F) :
    Submodule.span F (Set.range B) = Submodule.span F (Set.range C) ↔
      B.mulVecLin.ker = C.mulVecLin.ker := by
  let D : LinearMap.BilinForm F (Fin n → F) := dotProductBilin F F
  have hB : D.orthogonal (Submodule.span F (Set.range B)) = B.mulVecLin.ker :=
    rowSpan_orthogonal_eq_ker B
  have hC : D.orthogonal (Submodule.span F (Set.range C)) = C.mulVecLin.ker :=
    rowSpan_orthogonal_eq_ker C
  constructor
  · intro h
    rw [← hB, ← hC, h]
  · intro h
    have hnd : D.Nondegenerate := by
      constructor
      · intro x hx
        exact dotProduct_eq_zero x hx
      · intro y hy
        exact dotProduct_eq_zero y (fun x => (dotProduct_comm y x).trans (hy x))
    have hr : D.IsRefl := by
      intro x y hxy
      exact (dotProduct_comm y x).trans hxy
    have hsame := congrArg D.orthogonal (hB.trans (h.trans hC.symm))
    simpa only [LinearMap.BilinForm.orthogonal_orthogonal hnd hr] using hsame

private theorem binary_rank_kernel_row_equivalence (B C : Matrix (Fin k) (Fin n) F) :
    List.TFAE
      [ ∀ S : Finset (Fin n), (KL.cols B S).rank = (KL.cols C S).rank,
        B.mulVecLin.ker = C.mulVecLin.ker,
        Submodule.span F (Set.range B) = Submodule.span F (Set.range C) ] := by
  tfae_have 1 → 2 := kernel_eq_of_ranks_eq B C
  tfae_have 2 → 1 := ranks_eq_of_kernel_eq B C
  tfae_have 2 ↔ 3 := (row_eq_iff_kernel_eq B C).symm
  tfae_finish

theorem wishpool_solution : wishpool_target_prop := by
  intro k n B C
  exact binary_rank_kernel_row_equivalence B C
