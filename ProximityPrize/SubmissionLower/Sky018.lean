-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky017

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoSeed -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
def seeds (G : Decoders) (w z : K) : Fin 4 → Ω :=
  ![0,point G w z 4,0,point G w z 3]
def readSeeds : Fin 4 → R := ![0,MvPolynomial.X 4,0,MvPolynomial.X 3]
def seedPair (f : R →ₐ[Ω] E) : Fin 4 → E := f ∘ readSeeds
def seedProjection (f : R →ₐ[Ω] E) : Ideal (MvPolynomial (Fin 4) Ω) :=
  RingHom.ker (aeval (R:=Ω) (seedPair f))
theorem seeds_linear (i : Fin 4) : readSeeds i ∈ standard (Fin 5) Ω := by
  fin_cases i <;> simp [readSeeds,standard,MvPolynomial.mem_restrictTotalDegree]
theorem seeds_injective (G : Decoders) (w : K) : Function.Injective (seeds G w) := by
  intro x y h
  suffices he : x - w = y - w by simpa using congrArg (fun t => t+w) he
  apply (algebraMap K L).injective
  apply Polynomial.C_injective
  apply IsFractionRing.injective (Polynomial L) BaseField
  apply (algebraMap BaseField Ω).injective
  exact congrFun h 3
private theorem seed_fourth (a b c d e : BaseField) :
    (![a,b,c,d,e] : Fin 5 → BaseField) 4 = e := rfl
private theorem seed_third (a b c d e : BaseField) :
    (![a,b,c,d,e] : Fin 5 → BaseField) 3 = d := rfl
theorem seeds_eq (G : Decoders) (w z : K) : seeds G w z 1 = seeds G w z 3 ^ p7000 := by
  change point G w z 4 = point G w z 3 ^ p7000
  unfold point physicalPoint
  rw [seed_fourth,seed_third,map_pow]
theorem seed_maps (h : ∀ p, p ∈ J ↔ f p = 0) (hd : dim J ≤ 1) :
    dim (seedProjection f) ≤ 1 ∧
      mixed (seedProjection f) [varied Ω (MvPolynomial.X 1)] ≤ lineR J := by
  let a := aeval (R:=Ω) (seedPair f)
  have hs : Realize a f (standard (Fin 4) Ω) (standard (Fin 5) Ω) := by
    apply realize_standard
    · rw [map_one];exact ⟨1,(standard_good _ _).1,map_one f⟩
    · intro i
      unfold a
      rw [MvPolynomial.aeval_X]
      exact ⟨_,seeds_linear i,rfl⟩
  obtain ⟨hd,hm⟩ := projection (I:=seedProjection f) (fun _ => RingHom.mem_ker) h hs
    (fun _ _ => direct_self _) hd
  refine ⟨hd,?_⟩
  rw [lineR,T_varied]
  apply hm _ _ (varied_good _) (varied_good _)
  intro p hp
  have hx : (varied Ω (MvPolynomial.X 1 : MvPolynomial (Fin 4) Ω)).map a.toLinearMap =
      (varied Ω (MvPolynomial.X 4 : R)).map f.toLinearMap := by
    simp only [varied,Submodule.map_span,Set.image_insert_eq,Set.image_singleton,
      AlgHom.toLinearMap_apply,map_one]
    unfold a
    rw [MvPolynomial.aeval_X]
    rfl
  rw [← hx]
  exact mem_map_of_mem hp
theorem seed_samples (h : ∀ p, p ∈ J ↔ f p = 0) (hz : On G w J Γ) :
    ∀ z ∈ Γ, ∀ p ∈ seedProjection f, aeval (seeds G w z) p = 0 := by
  have hg : f.comp (aeval readSeeds) = aeval (seedPair f) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  intro z hZ p hp
  have hh : (aeval (R:=Ω) (point G w z)).comp (aeval readSeeds) = aeval (seeds G w z) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    fin_cases i <;> simp [readSeeds,seeds]
  rw [← hh,AlgHom.comp_apply]
  apply hz z hZ
  rw [h,← AlgHom.comp_apply f,hg]
  exact hp
theorem seed_graph (hf : ∀ p, p ∈ J ↔ f p = 0) (hd : dim J ≤ 1)
    (hz : On G w J Γ) {d : ℕ} (hp : 0 < d) (he : ∀ z ∈ Γ, seeds G w z 1 = seeds G w z 3 ^ d) :
    (Γ.card : ℚ) ≤ lineR J +
      d*mixed (seedProjection f) [varied Ω (MvPolynomial.X 3)] ∨
    (d:ℚ)*lineN J ≤ lineR J := by
  obtain ⟨hd',hr⟩ := seed_maps hf hd
  by_cases hn : MvPolynomial.X 1 - MvPolynomial.X 3 ^ d ∈ seedProjection f
  · right
    change aeval (R:=Ω) (seedPair f) _ = 0 at hn
    rw [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,sub_eq_zero] at hn
    rw [lineN,lineR,S_varied,T_varied]
    exact power_degree hd hf hp hn.symm
  · left
    have hP : (seedProjection f).IsPrime := RingHom.ker_isPrime _
    exact (graph_cut hP hd' (seeds_injective G w) (seed_samples hf hz) he hn).trans
      (add_le_add_left hr _)
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.seed_price (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ) :
    (Γ.card : ℚ) ≤ lineR J + p7000 * ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ∨
    (p7000:ℚ)*lineN J ≤ lineR J := by
  have hv : seedPair f = ![0,f (MvPolynomial.X 4),0,src E (0:Ω)] := by
    funext i
    fin_cases i <;> simp [seedPair,readSeeds,hf.seed,src_eq]
  have h := seed_projection hv (seed_maps hf.vanish hd).1
  rcases seed_graph hf.vanish hd hz (d:=p7000) (by decide) (fun z _ => seeds_eq G w z)
    with he|he
  · exact .inl (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _))
  · exact .inr he
end Iris71.Geo
end
end

/- IrisGeoVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable {C J : Ideal R} {P : Dual.Phase} {b : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
def pEquation : R := MvPolynomial.X 3 ^ p7000 - MvPolynomial.X 4
theorem pEquation_zero (G : Decoders) (b z : K) : aeval (point G b z) pEquation = 0 := by
  rw [pEquation,map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,sub_eq_zero]
  exact (seeds_eq G b z).symm
theorem seed_injective (G : Decoders) (b : K) : Function.Injective (fun z => point G b z 3) := by
  intro x y he
  simp only [third,sub_left_inj] at he
  exact label_injective he
theorem point_injective (G : Decoders) (b : K) : Function.Injective (point G b) :=
  fun _ _ he => seed_injective G b (congrFun he 3)
theorem constant_value (hz : On G b J Γ) (hu : ¬ Nonconstant J 0)
    (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    (Γ.card : ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p.input ht.low ht.high
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z : K) (hx : z ∈ Γ) : point G b z 0 = c := by
    have hh := hz z hx _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply Quartz71.Curve.decoder_inj hp Quartz71.Curve.value (hΓ hx) (hΓ hy)
  exact (algebraMap BaseField Ω).injective ((he x hx).trans (he y hy).symm)
open Algebra in
theorem some_varies (hj : J.IsPrime) (hd : 0 < dim J) : ∃ i, Nonconstant J i := by
  by_contra! hh
  choose c hc using fun i => not_forall_not.mp (hh i)
  let e := aeval (R:=Ω) c
  let q := Ideal.Quotient.mkₐ Ω J
  have he : (ofId Ω (R ⧸ J)).comp e = q := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    have hh : q (MvPolynomial.X i-MvPolynomial.C (c i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm
  have he' (x : R) : e x = 0 ↔ x ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change e x = 0 ↔ q x = 0
    rw [← he,AlgHom.comp_apply]
    exact (map_eq_zero_iff _ (ofId Ω (R ⧸ J)).injective).symm
  let g := Ideal.Quotient.liftₐ J e (fun x hx => (he' x).mpr hx)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
  have ht := trdeg_le_of_injective g hi
  rw [quotient_dimension hj,show trdeg Ω Ω = 0 from trdeg_eq_zero] at ht
  exact (not_le.mpr hd) (by exact_mod_cast ht)
theorem graph_fourth (hx : pEquation ∈ J) (hs : ¬ Nonconstant J 3) : ¬ Nonconstant J 4 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  intro ht
  apply ht (c^p7000)
  let q := Ideal.Quotient.mkₐ Ω J
  have he : q (MvPolynomial.X 3-MvPolynomial.C c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hc
  have he' : q pEquation = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_sub,sub_eq_zero] at he
  rw [pEquation,map_sub,map_pow,he,sub_eq_zero] at he'
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rw [map_sub,map_pow,map_pow,he',sub_self]
theorem vertical (hj : J.IsPrime) (hd : dim J = 1) (hx : pEquation ∈ J)
    (hs : ¬ Nonconstant J 3) (hz : On G b J Γ) :
    (Γ.card:ℚ) ≤ 7*lineH J := by
  have hn : 0 ≤ lineH J := div_nonneg (mixed_nonneg (l:=[«Y»])
    (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd.le) (by decide)
  rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · rw [h,Finset.card_empty,Nat.cast_zero];positivity
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  have eq (x : K) (hx : x ∈ Γ) : point G b x 3 = c := by
    have hh := hz x hx _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  obtain ⟨i,hi⟩ := some_varies hj (by omega)
  have hm : MvPolynomial.X i ∈ frame 1 2 := by
    fin_cases i
    · simpa only [pow_one,pow_zero,mul_one] using!
        (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide))
    · exact (hs hi).elim
    · exact (graph_fourth hx hs hi).elim
  apply le_trans _ (mixed_frame_line (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
  apply point_cut hj hd.le (frame_good ..) (hi (point G b z i)) _ (point_injective G b) hz
  · intro x hx'
    have he : x = z := seed_injective G b ((eq x hx').trans (eq z hz').symm)
    simp [he]
  apply sub_mem hm
  rw [show MvPolynomial.C _ = algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (frame_good 1 2).1
end Iris71.Geo
end
end

/- IrisGeoGraphCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
variable {C J : Ideal R} {L : List (Ideal R)} {A : System}
theorem graph_proper (hi : seedIdeal C = ⊥) : pEquation ∉ C := by
  intro h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 ^ p7000 - MvPolynomial.X 1
  have hq : q ∈ C.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact h
  rw [show C.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (aeval (R:=Ω) (![1,0] : Fin 2 → Ω)) hq
  simp [q] at he
theorem seed_first (hi : seedIdeal C = ⊥) : Nonconstant C 3 := by
  intro a h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 - MvPolynomial.C a
  have hq : q ∈ C.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    exact h
  rw [show C.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (aeval (R:=Ω) (![a+1,0] : Fin 2 → Ω)) hq
  simp [q] at he
theorem S_good : Good S := box_good ..
theorem T_good : Good T := box_good ..
theorem jet_good : Good «Y» := box_good ..
theorem S_image : liftSystem (Generic 1) (generic slotsS Ω) S = 1 := by
  rw [S_varied,varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
  change span (Generic 1) {1,generic slotsS Ω (seedPoly slotsS Ω 0)} = _
  rw [generic_right]
  apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
  rintro _ (rfl|hx)
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  rw [Set.mem_singleton_iff] at hx
  exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem S_square (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) :
    mixed C [S,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic slotsS Ω)
  have hs := seed_first hi
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  have hj : dim J ≤ 1 := by
    rw [hd,Fintype.card_fin] at hm
    unfold J
    omega
  have he := mixed_pow (l:=[]) (by simp [ProperList]) hj
    (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsS hp hs (l:=[S]) (by simpa [ProperList] using S_good) (by simp [hd]),
    List.map_cons,List.map_nil,S_image]
  exact he
theorem graph_member (m : ℕ) : (MvPolynomial.X 3 ^ m - MvPolynomial.X 4) ∈ S^m*T := by
  have hs : MvPolynomial.X 3 ∈ S := by rw [S_varied];exact varied_var _
  have ht : MvPolynomial.X 4 ∈ T := by rw [T_varied];exact varied_var _
  have h₁ := (S_good.pow m).1
  apply sub_mem
  · simpa only [mul_one] using mul_mem_mul (S.pow_mem_pow hs m) T_good.1
  simpa only [one_mul] using mul_mem_mul h₁ ht
theorem graph_mixed_aux (m : ℕ) (h : Divisor C (MvPolynomial.X 3 ^ m - MvPolynomial.X 4) 1 L) (hd : dim C = 2) (ha : Good A) :
    (L.map (fun J => mixed J [A])).sum ≤ m*mixed C [A,S]+mixed C [A,T] := by
  have hl : ProperList [A] := by simpa [ProperList] using ha
  have hh := h.globals [A] _ hl rfl ((S_good.pow m).mul T_good) (graph_member m)
  rw [mixed_mul hl hd.le (S_good.pow m) T_good,mixed_pow hl hd.le S_good,
    mixed_perm (hl.cons S_good) hd.le (List.Perm.swap _ _ _),
    mixed_perm (hl.cons T_good) hd.le (List.Perm.swap _ _ _)] at hh
  exact hh
theorem graph_mixed (h : Divisor C pEquation 1 L) (hd : dim C = 2) (ha : Good A) :
    (L.map (fun J => mixed J [A])).sum ≤ p7000*mixed C [A,S]+mixed C [A,T] :=
  graph_mixed_aux p7000 h hd ha
theorem graph_count (h : Divisor C pEquation 1 L) (hp : C.IsPrime)
    (hd : dim C = 2) (hi : seedIdeal C = ⊥) :
    (L.map lineN).sum ≤ surfaceN C := by
  have hh := graph_mixed h hd S_good
  rw [S_square hp hd hi,mul_zero,zero_add] at hh
  exact hh
end Iris71.Geo
end
end

/- IrisGeoAggregate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C J : Ideal R} {L : List (Ideal R)} {P : Dual.Phase}
variable {b : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem lineH_nn (hd : dim J ≤ 1) : 0 ≤ lineH J := div_nonneg (mixed_nonneg (l:=[«Y»])
  (by simpa [ProperList] using jet_good) hd) (by norm_num)
theorem lineN_nn (hd : dim J ≤ 1) : 0 ≤ lineN J :=
  mixed_nonneg (l:=[S]) (by simpa [ProperList] using S_good) hd
theorem lineN_pos (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3) : 1 ≤ lineN J := by
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  rw [hf.degree]
  exact_mod_cast (finrank_pos (R:=Generic 1) (M:=E))
theorem surfaceH_nn (hd : dim C ≤ 2) : 0 ≤ surfaceH C := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  exact div_nonneg (mixed_nonneg (hs.cons jet_good) hd) (by norm_num)
theorem surfaceJ_nn (hd : dim C ≤ 2) : 0 ≤ surfaceJ C := by
  have hs : ProperList [T] := by simpa [ProperList] using T_good
  exact div_nonneg (mixed_nonneg (hs.cons jet_good) hd) (by norm_num)
theorem surfaceN_nn (hd : dim C ≤ 2) : 0 ≤ surfaceN C := by
  have hs : ProperList [T] := by simpa [ProperList] using T_good
  exact mixed_nonneg (hs.cons S_good) hd
theorem list_bound {ι : Type} {s : List ι} {f : ι → ℚ} {i : ι}
    (hi : i ∈ s) (hf : ∀ j ∈ s, 0 ≤ f j) : f i ≤ (s.map f).sum := by
  induction s with
  | nil => simp at hi
  | cons a s ih =>
    have hh := hf a (by simp)
    have ht : ∀ j ∈ s, 0 ≤ f j := fun _ h => hf _ (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hs
    · exact le_add_of_nonneg_right (List.sum_nonneg (by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact ht j hj))
    exact (ih hs ht).trans (le_add_of_nonneg_left hh)
theorem graph_budget (h : Divisor C pEquation 1 L) (hp : C.IsPrime)
    (hd : dim C = 2) (hi : seedIdeal C = ⊥) {y z : ℚ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (L.map (fun J => y*lineH J+z*lineN J)).sum ≤
      y*(p7000*surfaceH C+surfaceJ C)+z*surfaceN C := by
  have h₁ (l : List (Ideal R)) :
      (l.map (fun J => y*lineH J+z*lineN J)).sum =
        y*((l.map (fun J => mixed J [«Y»])).sum/11003)+z*(l.map lineN).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineH
      ring
  rw [h₁]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (graph_count h hp hd hi) hz)
  apply mul_le_mul_of_nonneg_left _ hy
  unfold surfaceH surfaceJ
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (graph_mixed h hd jet_good) (by norm_num)
theorem graph_aggregate (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hn : surfaceN C < p7000) (hg : On G b C Γ) (p : Packet G b t h)
    (ht : Tuning P h) (hΓ : Γ ⊆ t)
    {x y z : ℚ} (hx : 0 ≤ x) (hy : 7*x ≤ y) (hz : x ≤ z)
    (hm : ∀ J : Ideal R, J.IsPrime → dim J = 1 → C ≤ J → pEquation ∈ J →
      Nonconstant J 3 → Nonconstant J 0 → lineN J < p7000 →
      ∀ Γ' ⊆ Γ, On G b J Γ' → x*(Γ':Finset K).card ≤ y*lineH J+z*lineN J) :
    x*Γ.card ≤ y*(p7000*surfaceH C+surfaceJ C)+z*surfaceN C := by
  obtain ⟨L,hL⟩ := proper_cut hp (graph_proper hi) (show dim C = 1+1 from hd)
  have h₁ : 0 ≤ y := by linarith only [hx,hy]
  have h₂ := hx.trans hz
  apply le_trans _ (graph_budget hL hp hd hi h₁ h₂)
  apply div_sum hL hp hd (graph_proper hi) hg (fun z _ => pEquation_zero G b z) hx
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hl,hf,hj'⟩ := hL.has J hj
  have hu := lineH_nn hj'.le
  have hs := lineN_nn hj'.le
  by_cases h₃ : Nonconstant J 3
  · by_cases h₀ : Nonconstant J 0
    · have hh := list_bound (f:=lineN) hj (fun i hi => lineN_nn (hL.has i hi).2.2.2.le)
      exact hm J hJ hj' hl hf h₃ h₀ (hh.trans_lt ((graph_count hL hp hd hi).trans_lt hn)) Γ' hsub h'
    have hh := constant_value h' h₀ p ht (hsub.trans hΓ)
    linarith only [mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
      mul_le_mul_of_nonneg_left (lineN_pos hJ hj' h₃) h₂]
  have hh := vertical hJ hj' hf h₃ h'
  linarith only [mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end Iris71.Geo
end
end

/- IrisPlaneDegree -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G : k[X][Y]} {x y d w i j : ℕ}
def stretch : k[X][Y] →+* k[X][Y] :=
  eval₂RingHom (mapRingHom C) (C («X» : k[X]) * «X»)
def total (F : k[X][Y]) : ℕ := (stretch F).natDegree
theorem stretch_coeff (F : k[X][Y]) (t j : ℕ) :
    ((stretch F).coeff t).coeff j =
      if j ≤ t then (F.coeff j).coeff (t-j) else 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,coeff_add,hp,hq]
    split <;> simp
  | monomial n p =>
    change ((eval₂ (mapRingHom C) (C («X» : k[X]) * «X») (monomial n p)).coeff t).coeff j = _
    rw [eval₂_monomial,mul_pow,← mul_assoc,coeff_mul_X_pow']
    rw [coeff_monomial,Finsupp.single_apply]
    rw [show (mapRingHom (C : k →+* k[X])) p = p.map C by rfl,← C_pow]
    by_cases hnj : n = j
    · subst j
      rw [ite_eq_left (rfl : n = n)]
      by_cases hnt : n ≤ t
      · rw [ite_eq_left hnt,ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,
          coeff_X_pow,ite_eq_left rfl,mul_one]
      · rw [ite_eq_right hnt,ite_eq_right hnt,coeff_zero]
    · rw [ite_eq_right hnj,coeff_zero,ite_self]
      by_cases hnt : n ≤ t
      · rw [ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,
          ite_eq_right (Ne.symm hnj),mul_zero]
      · rw [ite_eq_right hnt,coeff_zero]
theorem stretch_slot (F : k[X][Y]) (i j : ℕ) :
    ((stretch F).coeff (i+j)).coeff j = (F.coeff j).coeff i := by
  simp [stretch_coeff]
theorem stretch_ne (hF : F ≠ 0) : stretch F ≠ 0 := by
  intro h
  apply hF
  ext i j
  rw [← stretch_slot,h]
  simp
theorem total_mul (hF : F ≠ 0) (hG : G ≠ 0) :
    total (F*G) = total F + total G := by
  unfold total
  rw [map_mul,natDegree_mul (stretch_ne hF) (stretch_ne hG)]
theorem total_mul_le (F G : k[X][Y]) : total (F*G) ≤ total F + total G := by
  unfold total
  rw [map_mul]
  exact natDegree_mul_le
theorem total_sub_le (F G : k[X][Y]) : total (F-G) ≤ max (total F) (total G) := by
  unfold total
  rw [map_sub]
  exact natDegree_sub_le _ _
theorem total_le_iff : total F ≤ x ↔
    ∀ i j, x < i+j → (F.coeff j).coeff i = 0 := by
  constructor
  · intro h i j hij
    rw [← stretch_slot, coeff_eq_zero_of_natDegree_lt (h.trans_lt hij),coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro t ht
    ext j
    rw [stretch_coeff,coeff_zero]
    split
    · exact h _ _ (by omega)
    · rfl
theorem coeff_total_le (h : total F ≤ x) (hj : F.coeff j ≠ 0) :
    (F.coeff j).natDegree + j ≤ x := by
  by_contra! hlt
  have hz := total_le_iff.mp h _ _ hlt
  rw [coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hj) hz
theorem vertical_le_total (F : k[X][Y]) : F.natDegree ≤ total F := by
  by_cases hf : F = 0
  · simp [hf]
  have h := coeff_total_le (le_refl (total F))
    (show F.coeff F.natDegree ≠ 0 by simpa using leadingCoeff_ne_zero.mpr hf)
  omega
def Box (F : k[X][Y]) (d w : ℕ) : Prop := total F ≤ d ∧ F.natDegree ≤ w
theorem Box.coeff_zero (h : Box F d w) (hi : d < i+j ∨ w < j) :
    (F.coeff j).coeff i = 0 := by
  rcases hi with h₁|h₁
  · exact total_le_iff.mp h.1 i j h₁
  · rw [coeff_eq_zero_of_natDegree_lt (h.2.trans_lt h₁),Polynomial.coeff_zero]
theorem Box.of_coeff (h : ∀ i j, d < i+j ∨ w < j → (F.coeff j).coeff i = 0) :
    Box F d w := by
  refine ⟨total_le_iff.mpr (fun i j hij => h i j (.inl hij)),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  exact (h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
theorem Box.mul (hF : Box F d w) (hG : Box G x y) : Box (F*G) (d+x) (w+y) :=
  ⟨(total_mul_le F G).trans (Nat.add_le_add hF.1 hG.1),
    natDegree_mul_le.trans (Nat.add_le_add hF.2 hG.2)⟩
end Iris71.Plane
end
end

/- IrisPlaneBasis -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
def shape (d w : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (w+1)).sigma fun j => range (d+1-j)
variable {k : Type*} [Field k] {d w i j : ℕ}
theorem mem_shape : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w ↔ i+j ≤ d ∧ j ≤ w := by
  simp only [shape,mem_sigma,mem_range]
  omega
theorem shape_card (h : w ≤ d+1) :
    2*(shape d w).card + w*(w+1) = (w+1)*(2*d+2) := by
  simp only [shape,card_sigma,card_range]
  induction w with
  | zero => simp;omega
  | succ w ih =>
    rw [sum_range_succ]
    have hh := ih (by omega)
    have he := Nat.sub_add_cancel h
    nlinarith only [hh,he]
def build (d w : ℕ) : (↥(shape d w) → k) →ₗ[k] k[X][Y] where
  toFun c := ∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p))
  map_add' c e := by simp [sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    refine sum_congr rfl fun p _ => ?_
    ext i j
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_monomial,Finsupp.single_apply]
    split_ifs <;> simp [Finsupp.single_apply, mul_ite]
theorem build_coeff (c : ↥(shape d w) → k) (h : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w) :
    ((build d w c).coeff j).coeff i = c ⟨⟨j,i⟩,h⟩ := by
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = _
  simp only [finsetSum_coeff]
  rw [sum_eq_single_of_mem (⟨⟨j,i⟩,h⟩ : ↥(shape d w)) (mem_univ _)]
  · rw [coeff_monomial_same,coeff_monomial_same]
  · rintro ⟨⟨l,u⟩,hp⟩ _ hn
    by_cases hl : j = l
    · subst l
      have hi : i ≠ u := by
        rintro rfl
        exact hn rfl
      rw [coeff_monomial_same,coeff_monomial_of_ne _ hi]
    · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_box (c : ↥(shape d w) → k) : Box (build d w c) d w := by
  apply Box.of_coeff
  intro i j hij
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = 0
  simp only [finsetSum_coeff]
  apply sum_eq_zero
  rintro ⟨⟨l,u⟩,hp⟩ _
  have := mem_shape.mp hp
  by_cases hl : j = l
  · subst l
    rw [coeff_monomial_same,coeff_monomial_of_ne _ (show i ≠ u by omega)]
  · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_zero {c : ↥(shape d w) → k} (h : build d w c = 0) : c = 0 := by
  funext p
  rcases p with ⟨⟨j,i⟩,hp⟩
  rw [← build_coeff c hp,h]
  simp
def sample (d w u v : ℕ) : k[X][Y] →ₗ[k] (↥(shape d w) → k) where
  toFun P p := (P.coeff (v+p.val.1)).coeff (u+p.val.2)
  map_add' P Q := by funext p; simp
  map_smul' a P := by funext p; simp
theorem sample_zero {u v : ℕ} {F : k[X][Y]} (hz : sample d w u v F = 0)
    (hd : i+j ≤ d) (hw : j ≤ w) : (F.coeff (v+j)).coeff (u+i) = 0 :=
  congrFun hz ⟨⟨j,i⟩,mem_shape.mpr ⟨hd,hw⟩⟩
end Iris71.Plane
end
end

/- IrisPlaneSequence -/
section
noncomputable section
open Polynomial Finset
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable (α : E) (f : E →ₗ[k] k)
def phiCoeff (γ : E) (i : ℕ) : k :=
  ∑ j ∈ range (minpoly k α).natDegree,
    (minpoly k α).coeff (i+j+1) * f (α^j * γ)
def phiPoly (γ : E) : k[X] :=
  ∑ i ∈ range (minpoly k α).natDegree, monomial i (phiCoeff α f γ i)
theorem phiCoeff_zero (γ : E) {i : ℕ} (hi : (minpoly k α).natDegree ≤ i) :
    phiCoeff α f γ i = 0 := by
  apply sum_eq_zero
  intro j _
  rw [coeff_eq_zero_of_natDegree_lt (show (minpoly k α).natDegree < i+j+1 by omega),zero_mul]
theorem phi_coeff (γ : E) (i : ℕ) : (phiPoly α f γ).coeff i = phiCoeff α f γ i := by
  unfold phiPoly
  rw [finsetSum_coeff]
  rw [sum_eq_single i]
  · exact coeff_monomial_same _ _
  · exact fun j _ h => coeff_monomial_of_ne _ (Ne.symm h)
  · intro h
    rw [coeff_monomial_same,phiCoeff_zero _ _ _ (le_of_not_gt (mt mem_range.mpr h))]
def phi : E →ₗ[k] k[X] where
  toFun := phiPoly α f
  map_add' x y := by
    ext i
    simp only [coeff_add,phi_coeff,phiCoeff,mul_add,map_add,sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply,AddMonoidAlgebra.coeff_smul_apply,phi_coeff,phiCoeff,mul_smul_comm,
      map_smul,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
theorem phi_apply (γ : E) (i : ℕ) : (phi α f γ).coeff i = phiCoeff α f γ i :=
  phi_coeff α f γ i
theorem phi_succ_coeff (γ : E) (i : ℕ) :
    phiCoeff α f γ i =
      phiCoeff α f (α*γ) (i+1) + (minpoly k α).coeff (i+1)*f γ := by
  let A := minpoly k α
  let h := fun j => A.coeff (i+j+1) * f (α^j * γ)
  have hz : h A.natDegree = 0 := by
    unfold h
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+A.natDegree+1 by omega),zero_mul]
  have hsum : phiCoeff α f γ i = ∑ j ∈ range (A.natDegree+1), h j := by
    rw [sum_range_succ,hz,add_zero]; rfl
  rw [hsum,sum_range_succ']
  have h₀ : h 0 = A.coeff (i+1) * f γ := by simp [h]
  rw [h₀]
  congr 1
  unfold phiCoeff
  refine sum_congr rfl fun j _ => ?_
  unfold h
  rw [pow_succ,mul_assoc,show i+(j+1)+1 = i+1+j+1 by omega]
theorem phi_zero_coeff (γ : E) :
    phiCoeff α f (α*γ) 0 + (minpoly k α).coeff 0 * f γ = 0 := by
  let A := minpoly k α
  have h : (∑ i ∈ range (A.natDegree+1), A.coeff i • α^i) = 0 := by
    rw [← aeval_eq_sum_range]
    exact minpoly.aeval k α
  have he := congrArg (fun a => f (a * γ)) h
  simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,zero_mul,map_zero] at he
  rw [sum_range_succ'] at he
  simp only [pow_zero,one_mul,pow_succ,mul_assoc] at he
  simpa only [phiCoeff,zero_add] using he
theorem phi_shift (γ : E) : Polynomial.X * phi α f γ =
    phi α f (α*γ) + minpoly k α * C (f γ) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,coeff_add,coeff_mul_C,phi_apply,phi_zero_coeff]
  | succ i =>
    rw [coeff_X_mul,coeff_add,coeff_mul_C,phi_apply,phi_apply,phi_succ_coeff]
theorem phi_eval_shift (γ : E) :
    aeval α (phi α f (α*γ)) = α * aeval α (phi α f γ) := by
  have h := congrArg (aeval α) (phi_shift α f γ)
  simp only [map_mul,map_add,aeval_X,minpoly.aeval,zero_mul,add_zero] at h
  exact h.symm
theorem phi_zero_imp (hα : IsIntegral k α) {γ : E} (h : phi α f γ = 0) :
    f γ = 0 ∧ phi α f (α*γ) = 0 := by
  have hs := phi_shift α f γ
  rw [h,mul_zero] at hs
  have hc := congrArg (fun p : k[X] => p.coeff (minpoly k α).natDegree) hs
  simp only [coeff_zero,coeff_add,coeff_mul_C,phi_apply,phiCoeff_zero α f _ le_rfl,
    coeff_natDegree, (minpoly.monic hα).leadingCoeff,one_mul,zero_add] at hc
  have hz : f γ = 0 := hc.symm
  rw [hz,map_zero,mul_zero,add_zero] at hs
  exact ⟨hz,hs.symm⟩
end Iris71.Plane
end
end

/- IrisPlaneLow -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G S : k[X][Y]} {w j : ℕ}
theorem mul_coeff_range {A : Type*} [Semiring A] (F G : A[X]) (j : ℕ) :
    (F*G).coeff j = ∑ i ∈ range (j+1), F.coeff i * G.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
    F.coeff i * G.coeff l)]
def series (w : ℕ) (b : ℕ → k[X]) : k[X][Y] :=
  ∑ i ∈ range (w+1), monomial i (b i)
theorem series_coeff (w : ℕ) (b : ℕ → k[X]) (j : ℕ) :
    (series w b).coeff j = if j ≤ w then b j else 0 := by
  unfold series
  rw [finsetSum_coeff]
  by_cases h : j ≤ w
  · rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le h))
      (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi)), coeff_monomial_same,ite_eq_left h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => coeff_monomial_of_ne _
      (show j ≠ i by have := mem_range.mp hi; omega)
def low (w : ℕ) : k[X][Y] →ₗ[k] k[X][Y] where
  toFun F := series w F.coeff
  map_add' F G := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    simp only [series_coeff,coeff_add]
    split <;> simp
  map_smul' a F := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    simp only [series_coeff,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
    split <;> simp
theorem low_coeff (w : ℕ) (F : k[X][Y]) (j : ℕ) :
    (low w F).coeff j = if j ≤ w then F.coeff j else 0 :=
  series_coeff w F.coeff j
theorem low_box (w : ℕ) (F : k[X][Y]) : Box (low w F) (total F) w := by
  apply Box.of_coeff
  intro i j h
  rw [low_coeff]
  split
  · exact total_le_iff.mp le_rfl _ _ (by omega)
  · exact coeff_zero _
theorem low_mul_low_coeff (F G : k[X][Y]) (h : j ≤ w) :
    (F*low w G).coeff j = (F*G).coeff j := by
  rw [mul_coeff_range,mul_coeff_range]
  refine sum_congr rfl fun i hi => ?_
  rw [low_coeff,ite_eq_left ((Nat.sub_le j i).trans h)]
theorem low_mul_ne (h₀ : F.coeff 0 ≠ 0) (hs : S ≠ 0) (hw : S.natDegree ≤ w) :
    low w (F*S) ≠ 0 := by
  intro hz
  apply hs
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
  rw [coeff_zero]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_or_gt i w with hi|hi
    · have h := congrArg (fun P : k[X][Y] => P.coeff i) hz
      simp only [low_coeff,ite_eq_left hi,coeff_zero,mul_coeff_range] at h
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _)),Nat.sub_zero] at h
      · exact (mul_eq_zero.mp h).resolve_left h₀
      · intro j hj hj'
        have := mem_range.mp hj
        rw [ih (i-j) (by omega), mul_zero]
    · exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)
def comm (w : ℕ) (S F : k[X][Y]) : k[X][Y] →ₗ[k] k[X][Y] where
  toFun G := G * low w (F*S) - F * low w (G*S)
  map_add' G H := by simp only [add_mul,map_add,mul_add]; ring
  map_smul' a G := by
    simp only [RingHom.id_apply,smul_mul_assoc,map_smul,mul_smul_comm,smul_sub]
theorem comm_apply (w : ℕ) (S F G : k[X][Y]) :
    comm w S F G = G * low w (F*S) - F * low w (G*S) := rfl
theorem comm_low (h : j ≤ w) (S F G : k[X][Y]) :
    (comm w S F G).coeff j = 0 := by
  rw [comm_apply, coeff_sub,low_mul_low_coeff _ _ h,low_mul_low_coeff _ _ h,
    show G*(F*S)=F*(G*S) by ring, sub_self]
theorem comm_total (w : ℕ) (S F G : k[X][Y]) :
    total (comm w S F G) ≤ total G + total F + total S := by
  rw [comm_apply]
  apply (total_sub_le _ _).trans
  apply max_le
  · exact (total_mul_le _ _).trans ((Nat.add_le_add_left
      ((low_box w (F*S)).1.trans (total_mul_le F S)) _).trans (by omega))
  · exact (total_mul_le _ _).trans ((Nat.add_le_add_left
      ((low_box w (G*S)).1.trans (total_mul_le G S)) _).trans (by omega))
theorem comm_vertical {y : ℕ} (hf : F.natDegree = y) (hg : G.natDegree ≤ w+1)
    (h : (low w (F*S)).natDegree < y) : (comm w S F G).natDegree ≤ w+y := by
  rw [comm_apply]
  apply (natDegree_sub_le _ _).trans
  have hl := (low_box w (G*S)).2
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
end Iris71.Plane
end
end

/- IrisPlaneShift -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w : ℕ}
theorem phi_shift_pow {γ : E} {i : ℕ} (h : ∀ j < i, f (α^j*γ) = 0) :
    «X»^i * phi α f γ = phi α f (α^i * γ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' («X» : k[X]),mul_assoc,ih (fun j hj => h j (by omega)),
      phi_shift,h i (by omega),map_zero,mul_zero,add_zero,pow_succ',mul_assoc]
theorem phi_shift_poly (p : k[X]) {γ : E} (h : ∀ j < p.natDegree, f (α^j*γ) = 0) :
    p * phi α f γ = phi α f (aeval α p * γ) := by
  rw [aeval_eq_sum_range, sum_mul, map_sum]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,phi_shift_pow (fun j hj => h j (hj.trans_le hi')),
    smul_mul_assoc,map_smul,Polynomial.smul_eq_C_mul]
theorem phi_eval_pow (α γ : E) (f : E →ₗ[k] k) (i : ℕ) :
    aeval α (phi α f (α^i*γ)) = α^i * aeval α (phi α f γ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,phi_eval_shift,ih,mul_assoc]
theorem phi_eval_poly (α γ : E) (f : E →ₗ[k] k) (p : k[X]) :
    aeval α (p * phi α f γ) = aeval α (phi α f (aeval α p * γ)) := by
  rw [map_mul,aeval_eq_sum_range α (p := p), sum_mul,sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,phi_eval_pow]
theorem eval_sum {G : k[X][Y]} {m : ℕ} (hG : G.natDegree < m) (α β : E) :
    aevalAeval α β G = ∑ i ∈ range m, aeval α (G.coeff i) * β^i := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow' hG]
  simp only [map_sum,map_mul,aevalAeval_C,map_pow,aevalAeval_Y]
def Vanish (α β : E) (f : E →ₗ[k] k) (d w : ℕ) : Prop :=
  ∀ i j : ℕ, i+j ≤ d → j ≤ w → f (α^i*β^j) = 0
def seq (α β : E) (f : E →ₗ[k] k) (w : ℕ) : k[X][Y] :=
  series w fun i => phi α f (β^(w-i))
theorem seq_coeff (α β : E) (f : E →ₗ[k] k) (w i : ℕ) :
    (seq α β f w).coeff i = if i ≤ w then phi α f (β^(w-i)) else 0 :=
  series_coeff _ _ _
theorem seq_degree (α β : E) (f : E →ₗ[k] k) (w : ℕ) :
    (seq α β f w).natDegree ≤ w := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [seq_coeff,ite_eq_right hj.not_ge]
theorem seq_nonzero (hα : IsIntegral k α) {i j : ℕ} (hj : j ≤ w)
    (hn : f (α^i*β^j) ≠ 0) : seq α β f w ≠ 0 := by
  intro h
  have hz := congrArg (fun P : k[X][Y] => P.coeff (w-j)) h
  simp only [seq_coeff,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hj,coeff_zero] at hz
  have hpow : ∀ n : ℕ, phi α f (α^n*β^j) = 0 := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (phi_zero_imp α f hα ih).2
  exact hn (phi_zero_imp α f hα (hpow i)).1
theorem seq_bound (h : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    total (seq α β f w) + d + 2 ≤ (minpoly k α).natDegree + w := by
  have vanish : ∀ i j, (minpoly k α).natDegree + w < i+j+d+2 →
      ((seq α β f w).coeff j).coeff i = 0 := by
    intro i j hij
    rw [seq_coeff]
    split
    · rename_i hj
      rw [phi_apply]
      apply sum_eq_zero
      intro l hl
      rcases lt_or_ge (minpoly k α).natDegree (i+l+1) with hlt|hle
      · rw [coeff_eq_zero_of_natDegree_lt hlt,zero_mul]
      · rw [h l (w-j) (by omega) (by omega),mul_zero]
    · exact coeff_zero _
  have hsize : d+2 ≤ (minpoly k α).natDegree+w := by
    by_contra! hbad
    apply hs
    ext i j
    rw [vanish _ _ (by omega)]
    simp
  have htotal : total (seq α β f w) ≤ (minpoly k α).natDegree+w-(d+2) :=
    total_le_iff.mpr fun i j hij => vanish _ _ (by omega)
  omega
end Iris71.Plane
end
end

/- IrisPlaneTail -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
theorem low_seq_coeff (G : k[X][Y]) (h : j ≤ w) (α β : E) (f : E →ₗ[k] k) :
    (low w (G * seq α β f w)).coeff j =
      ∑ i ∈ range (j+1), G.coeff i * phi α f (β^(w-j+i)) := by
  rw [low_coeff,ite_eq_left h,mul_coeff_range]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [seq_coeff,ite_eq_left (show j-i ≤ w by omega),show w-(j-i) = w-j+i by omega]
theorem low_seq_short (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : F.natDegree ≤ j) (hj : j ≤ w) (hd : total F + w ≤ d + F.natDegree + 1) :
    (low w (F * seq α β f w)).coeff j = 0 := by
  rw [low_seq_coeff _ hj]
  have h : ∀ i ∈ range (j+1), F.coeff i * phi α f (β^(w-j+i)) =
      phi α f (aeval α (F.coeff i) * β^i * β^(w-j)) := by
    intro i hi
    have := mem_range.mp hi
    rw [mul_assoc,← pow_add,add_comm i]
    apply phi_shift_poly
    intro m hm
    have hn : F.coeff i ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hm
      omega
    have ht := coeff_total_le (le_refl (total F)) hn
    exact hf m _ (by omega) (by omega)
  simp_rw [sum_congr rfl h]
  rw [← map_sum,← sum_mul,← eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem low_seq_degree (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hd : total F + w ≤ d + F.natDegree + 1) :
    (low w (F * seq α β f w)).natDegree < F.natDegree := by
  suffices (low w (F * seq α β f w)).natDegree ≤ F.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases le_or_gt j w with hjw|hjw
  · exact low_seq_short hf hF (by omega) hjw hd
  · rw [low_coeff,ite_eq_right hjw.not_ge]
theorem low_seq_eval (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1)
    (j : ℕ) (f : E →ₗ[k] k) :
    aeval α ((low w (G * seq α β f w)).coeff j) =
      - ∑ l ∈ range (w+2), if j < l then
        aeval α (G.coeff l * phi α f (β^(w+l-j))) else 0 := by
  by_cases hj : j ≤ w
  · let h := fun l => aeval α (G.coeff l * phi α f (β^(w-j+l)))
    have ht : ∑ l ∈ range (w+2), h l = 0 := by
      have hm : ∀ l, h l = aeval α (phi α f (aeval α (G.coeff l) * β^l * β^(w-j))) := by
        intro l
        unfold h
        rw [phi_eval_poly, mul_assoc,←pow_add,add_comm l]
      simp_rw [hm]
      rw [← map_sum,← map_sum,← sum_mul,← eval_sum (Nat.lt_succ_of_le hg),hG,
        zero_mul,map_zero,map_zero]
    rw [low_seq_coeff _ hj,map_sum]
    apply eq_neg_of_add_eq_zero_left
    change (∑ l ∈ range (j+1), h l) + _ = 0
    have hsub : range (j+1) = (range (w+2)).filter (fun i => ¬j < i) := by
      ext i
      simp only [mem_range,mem_filter]
      omega
    rw [hsub,sum_filter,← sum_add_distrib]
    apply Eq.trans _ ht
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : j < i
    · rw [ite_eq_right (not_not.mpr hi),ite_eq_left hi,zero_add]
      unfold h
      rw [show w+i-j = w-j+i by omega]
    · rw [ite_eq_left hi,ite_eq_right hi,add_zero]
  · rw [low_coeff,ite_eq_right hj,map_zero]
    symm
    rw [neg_eq_zero]
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by omega)
end Iris71.Plane
end
end

/- IrisPlaneCommutator -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
theorem bounded_mul_coeff (hg : G.natDegree ≤ w+1) (hj : w+1 ≤ j) (F : k[X][Y]) :
    (G*F).coeff j = ∑ i ∈ range (w+2), G.coeff i * F.coeff (j-i) := by
  rw [mul_coeff_range]
  symm
  apply sum_subset (range_mono (show w+2 ≤ j+1 by omega))
  intro i hi h
  have hw := mt mem_range.mpr h
  rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega),zero_mul]
def tailTerm (α β : E) (f : E →ₗ[k] k) (w j : ℕ)
    (G F : k[X][Y]) (i l : ℕ) : E :=
  if j < i+l then
    aeval α (G.coeff i * F.coeff l * phi α f (β^(w+(i+l)-j))) else 0
theorem tailTerm_symm (α β : E) (f : E →ₗ[k] k) (w j : ℕ)
    (G F : k[X][Y]) (i l : ℕ) :
    tailTerm α β f w j G F i l = tailTerm α β f w j F G l i := by
  unfold tailTerm
  rw [add_comm i,mul_comm (G.coeff i)]
theorem product_eval_tail (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hg : G.natDegree ≤ w+1) (hj : w+1 ≤ j) (f : E →ₗ[k] k) :
    aeval α ((G*low w (F*seq α β f w)).coeff j) =
      -∑ i ∈ range (w+2), ∑ l ∈ range (w+2), tailTerm α β f w j G F i l := by
  rw [bounded_mul_coeff hg hj,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,low_seq_eval hF hf,mul_neg,mul_sum]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.mp hi
  have h : j-i < l ↔ j < i+l := by omega
  unfold tailTerm
  rw [if_congr h rfl rfl]
  split
  · rw [← map_mul,← mul_assoc,show w+l-(j-i) = w+(i+l)-j by omega]
  · simp
theorem comm_eval_zero (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1) (j : ℕ) (f : E →ₗ[k] k) :
    aeval α ((comm w (seq α β f w) F G).coeff j) = 0 := by
  rcases le_or_gt j w with hj|hj
  · rw [comm_low hj,map_zero]
  rw [comm_apply,coeff_sub,map_sub,product_eval_tail hF hf hg hj,
    product_eval_tail hG hg hf hj,sum_comm,sub_eq_zero]
  simp_rw [tailTerm_symm α β f w j G F]
theorem comm_dvd (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1) (j : ℕ) (f : E →ₗ[k] k) :
    minpoly k α ∣ (comm w (seq α β f w) F G).coeff j :=
  minpoly.dvd k α (comm_eval_zero hF hf hG hg j f)
theorem comm_kernel {S : k[X][Y]} (hF : Prime F)
    (hne : low w (F*S) ≠ 0) (hdeg : (low w (F*S)).natDegree < F.natDegree)
    (hz : comm w S F G = 0) : F ∣ G := by
  rw [comm_apply,sub_eq_zero] at hz
  have hdiv : F ∣ G * low w (F*S) := ⟨_,hz⟩
  exact (hF.dvd_or_dvd hdiv).resolve_right fun h => hdeg.not_ge (natDegree_le_of_dvd h hne)
end Iris71.Plane
end
end

/- IrisPlaneRead -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G Q : k[X][Y]} {A : k[X]} {w d x y : ℕ}
theorem sample_divisible (hlow : ∀ j ≤ w, Q.coeff j = 0)
    (hhigh : Q.natDegree ≤ w+y) (hdiv : ∀ j, A ∣ Q.coeff j)
    (ht : total Q ≤ d+A.natDegree+(w+1))
    (hz : sample d (y-1) A.natDegree (w+1) Q = 0) : Q = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_zero]
  by_contra hn
  have hj : w < j := lt_of_not_ge fun h => hn (hlow j h)
  have hj' : j ≤ Q.natDegree :=
    le_of_not_gt fun h => hn (coeff_eq_zero_of_natDegree_lt h)
  have hi := natDegree_le_of_dvd (hdiv j) hn
  have hsum := coeff_total_le ht hn
  have hzero := sample_zero (i := (Q.coeff j).natDegree-A.natDegree)
    (j := j-(w+1)) hz (by omega) (by omega)
  rw [Nat.add_sub_of_le (show w+1 ≤ j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
  exact leadingCoeff_ne_zero.mpr hn hzero
theorem sample_multiple (hF : F ≠ 0) (hdiv : F ∣ G)
    (hB : Box G d w)
    (hz : sample (d-total F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G = 0) :
    G = 0 := by
  obtain ⟨H,rfl⟩ := hdiv
  by_cases hH : H = 0
  · simp [hH]
  obtain ⟨hd,hw⟩ := hB
  rw [total_mul hF hH] at hd
  rw [natDegree_mul hF hH] at hw
  have ht := coeff_total_le (le_refl (total H)) (show H.coeff H.natDegree ≠ 0 by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hH)
  rw [coeff_natDegree] at ht
  have hzero := sample_zero (i := H.leadingCoeff.natDegree) (j := H.natDegree)
    hz (by omega) (by omega)
  rw [coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
  exact False.elim (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
def large (d w x y : ℕ) := d + w + x + y + 4
def narrow (w x y : ℕ) := w + 2*x + y + 1
theorem shape_difference {n : ℕ} (hy : 0 < y) (hw : y ≤ w+1)
    (h : (shape (large d w x y) (w+1)).card ≤ n +
      ((shape (large d w x y - x) (w+1-y)).card + (shape (narrow w x y) (y-1)).card)) :
    d*y + w*(x-y) + y^2 + 2*x + y ≤ n + 2*x*y + w*(y-x) := by
  have h₁ := shape_card (d := large d w x y) (w := w+1) (by unfold large; omega)
  have h₂ := shape_card (d := large d w x y - x) (w := w+1-y) (by unfold large; omega)
  have h₃ := shape_card (d := narrow w x y) (w := y-1) (by unfold narrow; omega)
  have h₄ : (x-y) + y = (y-x) + x := by omega
  have h₅ := congrArg (w * ·) h₄
  have h₆ := Nat.sub_add_cancel hw
  have h₇ := Nat.sub_add_cancel (show 1 ≤ y by omega)
  have h₈ := Nat.sub_add_cancel (show x ≤ large d w x y by unfold large; omega)
  zify at h h₁ h₂ h₃ h₅ h₆ h₇ h₈ ⊢
  have he := sub_eq_of_eq_add (show ((w:ℤ)+1) = ↑(w+1-y) + (y:ℤ) by linarith only [h₆])
  rw [← he] at h₂
  have he' := sub_eq_of_eq_add (show (y:ℤ) = ↑(y-1) + (1:ℤ) by linarith only [h₇])
  rw [← he'] at h₃
  have he'' := sub_eq_of_eq_add (show (large d w x y:ℤ) = ↑(large d w x y - x) + (x:ℤ) by linarith only [h₈])
  rw [← he''] at h₂
  unfold large narrow at *
  push_cast at *
  linarith only [h,h₁,h₂,h₃,h₅]
end Iris71.Plane
end
end

/- IrisPlaneRank -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def reading (α β : E) (f : E →ₗ[k] k) (F : k[X][Y]) (d w : ℕ) :=
  let x := total F
  let y := F.natDegree
  let U := sample (large d w x y - x) (w+1-y) F.leadingCoeff.natDegree y (k := k)
  let V := sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) (k := k)
  ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
    (build (large d w x y) (w+1))
theorem reading_injective (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F + w ≤ d + F.natDegree + 1)
    (hf : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    Function.Injective (reading α β f F d w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let x := total F
  let y := F.natDegree
  let m := large d w x y
  let G := build m (w+1) c
  let Q := comm w (seq α β f w) F G
  have hval : aevalAeval α β G = 0 := congrArg Prod.fst hc
  have hlead : sample (m-x) (w+1-y) F.leadingCoeff.natDegree y G = 0 :=
    congrArg (fun v => v.2.1) hc
  have hslice : sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) Q = 0 :=
    congrArg (fun v => v.2.2) hc
  have hb : Box G m (w+1) := build_box c
  have hl := low_seq_degree hf hF hy hd
  have hv : Q.natDegree ≤ w+y := comm_vertical rfl hb.2 hl
  have hq : total Q ≤ narrow w x y + (minpoly k α).natDegree + (w+1) := by
    have hq₀ : total Q ≤ total G + x + total (seq α β f w) := comm_total _ _ _ _
    have h₁ := seq_bound hf hs
    have h₂ : total G ≤ large d w x y := hb.1
    unfold narrow
    unfold large at h₂
    omega
  have hz : Q = 0 := sample_divisible (fun _ hj => comm_low hj _ _ _) hv
    (fun j => comm_dvd hF hw hval hb.2 j f) hq hslice
  have hne := low_mul_ne h₀ hs (seq_degree α β f w)
  have hg := comm_kernel hp hne hl hz
  exact build_zero (sample_multiple hp.ne_zero hg hb hlead)
theorem functional_bound [FiniteDimensional k E] (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F + w ≤ d + F.natDegree + 1)
    (hf : Vanish α β f d w) {i j : ℕ} (hj : j ≤ w) (hne : f (α^i*β^j) ≠ 0) :
    d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree
      ≤ finrank k E + 2*total F*F.natDegree := by
  have hα := Algebra.IsIntegral.isIntegral (R := k) α
  have hs := seq_nonzero hα hj hne
  have hi := reading_injective hp h₀ hF hy hw hd hf hs
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
  have hx := shape_difference hy hw h
  rw [Nat.sub_eq_zero_of_le (vertical_le_total F), mul_zero, add_zero] at hx
  exact hx
end Iris71.Plane
end
end

/- IrisPlaneSpan -/
section
set_option maxHeartbeats 1250000
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
theorem eval_surjective (h : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    Function.Surjective (aevalAeval α β : k[X][Y] →ₐ[k] E) := by
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with rfl|hx
  · exact ⟨C Polynomial.X,aevalAeval_X _ _⟩
  · rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨Polynomial.X,aevalAeval_Y _ _⟩
theorem exists_active_coeff (hF : Prime F) (hy : 0 < F.natDegree)
    (hα : IsIntegral k α) :
    ∃ j ≤ F.natDegree, aeval α (F.coeff j) ≠ 0 := by
  by_contra! h
  have hd : C (minpoly k α) ∣ F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rcases le_or_gt i F.natDegree with hi|hi
    · exact minpoly.dvd _ _ (h _ hi)
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      exact dvd_zero _
  obtain ⟨P,hp⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit hp with hu|hu
  · exact (minpoly.irreducible hα).not_isUnit (Polynomial.isUnit_C.mp hu)
  · have hl := natDegree_mul_le (p := C (minpoly k α)) (q := P)
    rw [← hp,natDegree_C,natDegree_eq_zero_of_isUnit hu] at hl
    omega
variable [FiniteDimensional k E]
theorem inverse_eval (α : E) (p : k[X]) :
    ∃ q : k[X], aeval α q = (aeval α p)⁻¹ := by
  have h := Algebra.IsIntegral.isIntegral (R := k) (aeval α p)
  have hsub : Algebra.adjoin k ({aeval α p} : Set E) ≤ (aeval (R := k) α).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨p,rfl⟩)
  exact hsub h.inv_mem_adjoin
theorem zero_functional (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hz : ∀ i j : ℕ, j ≤ w → f (α^i*β^j) = 0) : f = 0 := by
  classical
  let I := (range (F.natDegree+1)).filter fun j => aeval α (F.coeff j) ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨j,hj,h⟩ := exists_active_coeff hp hy
      (Algebra.IsIntegral.isIntegral (R := k) α)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h⟩⟩
  let m := I.max' hI
  have hm := mem_filter.mp (I.max'_mem hI)
  have hm' : m ≤ w+1 := (Nat.le_of_lt_succ (mem_range.mp hm.1)).trans hw
  have hne : aeval α (F.coeff m) ≠ 0 := hm.2
  obtain ⟨q,hq⟩ := inverse_eval α (F.coeff m)
  have hall : ∀ j : ℕ, ∀ p : k[X], f (aeval α p * β^j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro p
      rcases le_or_gt j w with hj|hj
      · rw [aeval_eq_sum_range,sum_mul,map_sum]
        refine sum_eq_zero fun i _ => ?_
        rw [smul_mul_assoc,map_smul,hz _ _ hj,smul_zero]
      let c := aeval α (p*q) * β^(j-m)
      have hsum := congrArg (fun x => f (x*c)) hF
      simp only [eval_sum (Nat.lt_succ_self F.natDegree),sum_mul,map_sum,zero_mul,map_zero] at hsum
      rw [sum_eq_single_of_mem m hm.1] at hsum
      · have heq : aeval α (F.coeff m) * β^m * c = aeval α p * β^j := by
          unfold c
          rw [map_mul,hq]
          calc
            _ = (aeval α (F.coeff m) * (aeval α (F.coeff m))⁻¹) *
                aeval α p * β^(j-m+m) := by rw [pow_add]; ring
            _ = _ := by rw [mul_inv_cancel₀ hne,one_mul,Nat.sub_add_cancel (by omega)]
        rwa [heq] at hsum
      · intro i hi him
        rcases lt_or_gt_of_ne him with hlt|hgt
        · have hsmall : i+(j-m) < j := by omega
          convert ih _ hsmall (F.coeff i*(p*q)) using 2
          unfold c
          simp only [map_mul,pow_add]
          ring
        · have h₀ : aeval α (F.coeff i) = 0 := by
            by_contra hi'
            exact hgt.not_ge (le_max' I i (mem_filter.mpr ⟨hi,hi'⟩))
          rw [h₀,zero_mul,zero_mul,map_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨G,rfl⟩ := eval_surjective hgen x
  rw [LinearMap.zero_apply,eval_sum (Nat.lt_succ_self _),map_sum]
  exact sum_eq_zero fun j _ => hall j _
def support (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) : Submodule k E :=
  Submodule.span k {v | ∃ i j : ℕ, i+j ≤ d ∧ j ≤ w ∧ v = α^i*β^j}
theorem span_of_constant_ne (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F+w ≤ d+F.natDegree+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*total F*F.natDegree <
      d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree) :
    support k α β d w = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hv : Vanish α β f d w := fun i j hi hj =>
    (Submodule.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨i,j,hi,hj,rfl⟩)
  apply zero_functional hp hF hy hw hgen
  intro i j hj
  by_contra h
  exact hn.not_ge (functional_bound hp h₀ hF hy hw hd hv hj h)
end Iris71.Plane
end
end
