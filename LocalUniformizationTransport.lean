import FormalConjectures.Wikipedia.LocalUniformization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Valuation.Integral

open IsLocalRing ValuationSubring

namespace LocalUniformizationTransport

theorem map_model {k L M : Type*} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] (f : L ≃ₐ[k] M) (V : ValuationSubring L)
    (h : V.HasLocalUniformization k) :
    (V.comap f.symm.toRingHom).HasLocalUniformization k := by
  obtain ⟨A, hA, hfin, hfrac, hreg⟩ := h
  let W := V.comap f.symm.toRingHom
  let B := A.map f.toAlgHom
  let e : A ≃ₐ[k] B := A.equivMapOfInjective f.toAlgHom f.injective
  have he (a : A) : (e a : M) = f a := rfl
  have hB (b : B) : (b : M) ∈ W := by
    obtain ⟨a, rfl⟩ := e.surjective b
    change f.symm (e a : M) ∈ V
    simpa only [he, AlgEquiv.symm_apply_apply] using hA a
  refine ⟨B, hB, Algebra.FiniteType.of_surjective e.toAlgHom e.surjective, ?_, ?_⟩
  · apply IsFractionRing.of_field
    intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj
      (nonZeroDivisors A) (f.symm z)
    have hy : (y.val : L) ≠ 0 := by
      exact fun hz => (mem_nonZeroDivisors_iff_ne_zero.mp y.property)
        (Subtype.ext hz)
    have hx : f.symm z = (x : L) / (y.val : L) := (eq_div_iff_mul_eq hy).2 hxy
    refine ⟨e x, e y.val, ?_⟩
    change z = (e x : M) / (e y.val : M)
    simpa only [he, map_div₀, AlgEquiv.apply_symm_apply] using congrArg f hx
  · let g : W ≃+* V := RingEquiv.ofBijective
      (f.symm.toRingHom.comp W.subtype |>.codRestrict V (fun w => w.property))
      ⟨fun x y hxy => Subtype.ext (f.symm.injective (congrArg Subtype.val hxy)),
       fun x => ⟨⟨f x, by change f.symm (f x) ∈ V; simp⟩,
         Subtype.ext (f.symm_apply_apply x)⟩⟩
    have hg (a : A) :
        g ⟨(e a : M), hB (e a)⟩ = ⟨(a : L), hA a⟩ :=
      Subtype.ext (by change f.symm (e a : M) = a; rw [he, f.symm_apply_apply])
    have hmem (a : A) : e a ∈ W.centerOn B hB ↔ a ∈ V.centerOn A hA := by
      change (⟨(e a : M), hB (e a)⟩ : W) ∈ maximalIdeal W ↔
        (⟨(a : L), hA a⟩ : V) ∈ maximalIdeal V
      rw [← hg a]
      change (¬ IsUnit (⟨(e a : M), hB (e a)⟩ : W)) ↔ ¬ IsUnit (g ⟨_, _⟩)
      exact not_congr ⟨fun hx => hx.map g.toMonoidHom, fun hx => by
        simpa using hx.map g.symm.toMonoidHom⟩
    have hcompl : (V.centerOn A hA).primeCompl.map e.toMonoidHom =
        (W.centerOn B hB).primeCompl := by
      ext b
      obtain ⟨a, rfl⟩ := e.surjective b
      rw [Submonoid.mem_map]
      simp only [Ideal.mem_primeCompl_iff, hmem]
      exact ⟨fun ⟨x, hx, hxa⟩ => e.injective hxa ▸ hx, fun hx => ⟨a, hx, rfl⟩⟩
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (V.centerOn A hA))
      (Localization.AtPrime (W.centerOn B hB)) e.toRingEquiv hcompl)

/-- A finite extension in which the valuation is uniformized can be embedded in the
fixed algebraic closure without changing either the restricted valuation or regularity. -/
theorem embed_witness {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional F L] (V : ValuationSubring F) (W : ValuationSubring L)
    (hw : W.comap (algebraMap F L) = V) (h : W.HasLocalUniformization k) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (W' : ValuationSubring E), W'.comap (algebraMap F E) = V ∧
        W'.HasLocalUniformization k := by
  let i : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let E := i.fieldRange
  let e : L ≃ₐ[F] E := i.equivFieldRange
  let f : L ≃ₐ[k] E := e.restrictScalars k
  let W' := W.comap f.symm.toRingHom
  refine ⟨E, e.toLinearEquiv.finiteDimensional, W', ?_, map_model f W h⟩
  ext z
  have hz : f.symm (algebraMap F E z) = algebraMap F L z := e.symm.commutes z
  change f.symm (algebraMap F E z) ∈ W ↔ z ∈ V
  rw [hz, ← hw]
  rfl

/-- Every valuation containing the ground field contains an affine model of the function field. -/
theorem exists_affine_model {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (V : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ V) :
    ∃ A : Subalgebra k F, (∀ a : A, (a : F) ∈ V) ∧
      Algebra.FiniteType k A ∧ IsFractionRing A F := by
  classical
  obtain ⟨A, S, hA, hS⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k F).mp inferInstance
  obtain ⟨gen, hgen⟩ := hA.out
  let flip (x : F) := if x ∈ V then x else x⁻¹
  let T := gen.image (fun a : A => flip a)
  let B := Algebra.adjoin k (T : Set F)
  let W : Subalgebra k F := { V.toSubring with algebraMap_mem' := hk }
  have hBV : B ≤ W := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    change flip a ∈ V
    by_cases ha : (a : F) ∈ V
    · simpa only [flip, if_pos ha] using ha
    · simpa only [flip, if_neg ha] using (V.mem_or_inv_mem a).resolve_left ha
  let K := IntermediateField.adjoin k (T : Set F)
  have hAK : A ≤ K.toSubalgebra := by
    have aux : Algebra.adjoin k (A.val '' (gen : Set A)) ≤ K.toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      change (a : F) ∈ K
      have hf : flip a ∈ K := IntermediateField.subset_adjoin k _
        (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      by_cases hv : (a : F) ∈ V
      · simpa only [flip, if_pos hv] using hf
      · have hi : (a : F)⁻¹ ∈ K := by simpa only [flip, if_neg hv] using hf
        simpa only [inv_inv] using K.inv_mem hi
    rw [Algebra.adjoin_image, hgen, Algebra.map_top, Subalgebra.range_val] at aux
    simpa using aux
  refine ⟨B, fun a => hBV a.property, ?_, IsFractionRing.of_field B F ?_⟩
  · exact Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  intro z
  have hz : z ∈ K := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S z
    have hunit := IsLocalization.map_units F b
    have hb : (b.val : F) ≠ 0 := hunit.ne_zero
    have heq : z = (a : F) / (b.val : F) := (eq_div_iff_mul_eq hb).2 hab
    rw [heq]
    exact K.div_mem (hAK a.property) (hAK b.val.property)
  obtain ⟨x, hx, y, hy, hxy⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩


/-- A regular model over a finite-type extension of the ground field is still a
regular model over the ground field. In particular, this applies to a finite
purely inseparable change of constants. -/
theorem restrict_base {k k' L : Type*} [Field k] [Field k'] [Field L]
    [Algebra k k'] [Algebra k L] [Algebra k' L] [IsScalarTower k k' L]
    [Algebra.FiniteType k k'] (W : ValuationSubring L)
    (h : W.HasLocalUniformization k') : W.HasLocalUniformization k := by
  obtain ⟨A, hA, hfin, hfrac, hreg⟩ := h
  have hcomp : Algebra.FiniteType k A := Algebra.FiniteType.trans ‹_› hfin
  exact ⟨A.restrictScalars k, hA, hcomp, hfrac, hreg⟩

/-- A valuation containing the ground field is trivial on an algebraic extension. -/
theorem eq_top_of_algebraic {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] (V : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ V) : V = ⊤ := by
  let W := V.valuation.valuationSubring
  let f : k →+* W := (algebraMap k F).codRestrict W
    (by simpa only [W, ValuationSubring.valuationSubring_valuation] using hk)
  let : Algebra k W := f.toAlgebra
  let : IsScalarTower k W F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply top_unique
  intro x _
  have hi : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hx := (Valuation.valuationSubring.integers V.valuation).isIntegral_iff_v_le_one.mp
    (hi.tower_top (A := W))
  exact (V.valuation_le_one_iff _).mp hx

/-- The exact finite-extension conclusion holds when the original field extension is
algebraic. The witness can be taken to be the original field up to isomorphism. -/
theorem after_finite_extension_of_algebraic {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra.EssFiniteType k F] [Algebra.IsAlgebraic k F]
    (V : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ V) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (W : ValuationSubring E), W.comap (algebraMap F E) = V ∧
        W.HasLocalUniformization k := by
  obtain ⟨A, _, hfin, hfrac⟩ := exists_affine_model V hk
  have h : V.HasLocalUniformization k := by
    rw [eq_top_of_algebraic V hk]
    exact LocalUniformization.hasLocalUniformization_top A
  exact embed_witness V V (by ext x; rfl) h

end LocalUniformizationTransport

#print axioms LocalUniformizationTransport.embed_witness
#print axioms LocalUniformizationTransport.exists_affine_model
#print axioms LocalUniformizationTransport.restrict_base
#print axioms LocalUniformizationTransport.eq_top_of_algebraic
#print axioms LocalUniformizationTransport.after_finite_extension_of_algebraic

