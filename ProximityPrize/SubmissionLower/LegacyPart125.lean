-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart124

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
def charge (H B : ℕ) (ℓ : ℕ := 389397) := 3 * (3 + max (85598 / B) ℓ)^2 * (H*B^2+2*B)
theorem Scale.price (h : Scale H B) (hs : charge H B ℓ < s.card) :
    allowance (scaleRate H B ℓ) (Nat.card Axis) * 3 < s.card * ∏ i, weights H B i := by
  have hp : 0 < B * H * H := Nat.mul_pos (Nat.mul_pos h.y h.x) h.x
  rw [axis_size,Fintype.prod_option]
  norm_num [Fin.prod_univ_succ,weights,allowance,scaleRate,limit]
  unfold charge at hs
  convert Nat.mul_lt_mul_of_pos_right hs hp using 1 <;> ring
theorem Grid.lower_dimension (V : Grid f s H B (H*B+2)) {p : JetRing}
    (hne : p ≠ 0) (hp : Limits H B B p) (hz : ∀ z ∈ s, eval (atJet f z) p = 0) :
    dim V.P ≤ 2 := by
  have hb := V.scale.aux.1
  obtain ⟨Q,hQ,heq⟩ := lift_cost (H := H) (B := B) hp (mul_comm _ _).le le_rfl V.c
  have hc : 1 < ((H*B+2 : ℕ) : ℚ) := by exact_mod_cast (show 1 < H*B+2 by omega)
  have hd : (Fintype.card (Fin 2) : ℚ) < ((H*B+2 : ℕ) : ℚ) := by
    rw [Fintype.card_fin]; exact_mod_cast (show 2 < H*B+2 by omega)
  have hm : Q ∈ V.P := by
    refine V.dense.impose (by linarith) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',hproj⟩ := V.projected y hy
      rw [thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast (hQ.trans_lt (show H*B < H*B+2 by omega))
  have hP : (graph group Generic).IsPrime := RingHom.ker_isPrime _
  have hn : Q ∉ graph group Generic := by
    rw [graph,RingHom.mem_ker,heq]
    exact (map_ne_zero_iff _ (pull_injective _ V.scale.pos _)).mpr hne
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hn le_rfl).1
  have hr : dim V.P ≤ dim (graph group Generic ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
  exact (hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud (f : Decoders) (s : Finset K) (H B : ℕ) (ℓ : ℕ := 389397) := Grid f s H B (limit H B ℓ)
theorem Scale.choose (h : Scale H B) (hs : charge H B ℓ < s.card) {p : JetRing}
    (hne : p ≠ 0) (hp : Limits H B B p) (hz : ∀ z ∈ s, eval (atJet f z) p = 0) :
    Nonempty (Cloud f s H B ℓ) := by
  have hcard := h.price hs
  rw [← Finset.card_image_of_injective s (atJet_inj f)] at hcard
  obtain ⟨c,T,hT,hproj⟩ := full_fibres h.pos h.small (s.image (atJet f))
  rw [← hT] at hcard
  let R' := scaleRate H B ℓ
  let y : ℕ → ℚ := fun i => (allowance R' i : ℚ)
  have hpos (i : ℕ) : 0 < y i := by
    unfold y
    exact_mod_cast (allowance_pos R' (fun j => lt_of_lt_of_le (by omega) (h.rate (ℓ := ℓ) j)) i)
  obtain ⟨P,hcl,hu⟩ := bill.choose (T := T) (p := y) (by simp [y,allowance]) hpos
    (by unfold y; exact_mod_cast hcard)
  have hv : Concentrated (R' (dim P)) (T.image (segPoint group)) P := by
    refine ⟨y,hpos,?_,hcl⟩
    change (allowance R' (dim P - 1) : ℚ) * R' (dim P) ≤ allowance R' (dim P)
    suffices hh : allowance R' (dim P - 1) * R' (dim P) = allowance R' (dim P) by
      exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  have hm : ∀ x ∈ T, ∃ z ∈ s, project (weights H B) c x = atJet f z := by
    intro x hx
    obtain ⟨z,hz,hv⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,hv.symm⟩
  by_cases hd : dim P = 3
  · have hr : R' (dim P) = H*B+2 := by simp [R',scaleRate,hd]
    rw [hr] at hv
    let V : Grid f s H B (H*B+2) := ⟨c,T,P,hv,hm,h⟩
    have hh : dim P ≤ 2 := V.lower_dimension hne hp hz
    omega
  · have hr : R' (dim P) = limit H B ℓ := by simp [R',scaleRate,hd]
    rw [hr] at hv
    exact ⟨⟨c,T,P,hv,hm,h⟩⟩
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
namespace Grid
variable (V : Cloud f s H B ℓ)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := s.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project (weights H B) V.c x = atJet f z
theorem sub : V.labels ⊆ s := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project (weights H B) V.c x = atJet f z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
theorem above (V : Cloud f s H B ℓ) : H*B+2 ≤ limit H B ℓ := by
  have := V.scale.aux.1
  unfold limit
  rw [Nat.add_mul]
  omega
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < limit H B ℓ := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < limit H B ℓ by have := V.scale.aux.1; have := V.above; omega)
include V in
theorem one_lt : 1 < (limit H B ℓ : ℚ) := by
  exact_mod_cast (show 1 < limit H B ℓ by have := V.above; omega)
include V in
theorem pay_pos : 0 < (limit H B ℓ : ℚ) := by linarith [V.one_lt]
theorem inhabited : V.labels.Nonempty := by
  obtain ⟨x,hx⟩ := V.dense.samples V.pay_pos
  obtain ⟨z,hz,_⟩ := V.labelled x hx
  exact ⟨z,hz⟩
def floor : Ideal (JetRing) := V.P.comap (lineLift group)
def locus : Ideal (JetRing) := downstairs (weights H B) V.c V.floor
theorem prime : V.locus.IsPrime := prime_down (V.dense.prime.comap _)
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ V.scale.pos]
  let g : JetRing ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : JetRing) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
variable {p : JetRing} {j₁ j₂ W e : ℕ}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet f z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show lineLift group (pull (weights H B) V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity (h : Limits j₁ j₂ W p)
    (hz : B*j₁ ≤ e) (hy : H*j₂ ≤ e)
    (he : e < limit H B ℓ) (hv : ∀ z ∈ V.labels, eval (atJet f z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost h hz hy V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull (weights H B) V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
namespace Grid
variable (V : Cloud f s H B ℓ)
theorem nonconstant (a : Generic) : MvPolynomial.X (some 0) - C a ∉ V.locus := by
  intro he
  obtain ⟨z,hz⟩ := V.inhabited
  have hv (x : K) (hx : x ∈ V.labels) : atJet f x (some 0) = a := by
    simpa [sub_eq_zero] using V.on he hx
  have hs (x : K) (hx : x ∈ V.labels) : x = z :=
    (toGeneric.comp Polynomial.C).injective ((hv x hx).trans (hv z hz).symm)
  have linear (i : Axis) : MvPolynomial.X i - C (atJet f z i) ∈ V.locus := by
    refine V.identity (j₁ := 1) (j₂ := 1) (W := 1) (e := H*B)
      (Limits.sub ?_ (Limits.const _)) (by simpa using V.scale.aux.2.2)
      (by simpa using V.scale.aux.2.1) (by have := V.above; omega) ?_
    · cases i with
      | none => exact Limits.label_var.mono le_rfl (by decide) (by decide)
      | some i => exact (Limits.jet_var i).mono (by decide) le_rfl (by omega)
    · intro x hx
      rw [hs x hx]; simp
  have hsub : zeroLocus Generic V.locus ⊆ {atJet f z} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    funext i
    have ht := hx _ (linear i)
    simpa [sub_eq_zero] using ht
  have hz0 := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mp
    ((Set.finite_singleton _).subset hsub)
  exact V.dense.positive.ne' (V.dim_locus.symm.trans hz0)
def live (p : JetRing) := V.labels.filter (fun z => eval (atJet f z) p ≠ 0)
def pin (x : K) : JetRing := MvPolynomial.X (some 0) - C (toGeneric (Polynomial.C x))
theorem pins (T : Finset K) : Limits 0 T.card 0 (∏ z ∈ T, pin z) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    simpa using (Limits.const (d := 1) (H := 0) (B := 0) (W := 0) (1 : Generic))
  | @insert a t ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,add_comm t.card]
    exact ((Limits.jet_var (0 : Fin 2)).sub (Limits.const _)).mul ih
theorem many {p : JetRing} (h : Limits (2*H) (2*B) j p) (hn : p ∉ V.locus) :
    85599 ≤ (V.live p).card := by
  by_contra! hl
  have hp := h.mul (pins (V.live p))
  have hm : p * ∏ z ∈ V.live p, pin z ∈ V.locus := by
    refine V.identity hp (e := H*(2*B+85598)) ?_ ?_ ?_ ?_
    · rw [add_zero]
      nlinarith
    · exact Nat.mul_le_mul_left H (by omega)
    · have h₁ : 85598 < (max (85598 / B) ℓ + 1)*B :=
        (Nat.div_lt_iff_lt_mul V.scale.y).mp (Nat.lt_succ_of_le (le_max_left ..))
      unfold limit
      convert Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h₁ (2*B)) V.scale.x using 1 <;> ring
    intro z hz
    rw [map_mul,map_prod]
    by_cases he : eval (atJet f z) p = 0
    · rw [he,zero_mul]
    have hlz : z ∈ V.live p := mem_filter.mpr ⟨hz,he⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hlz (by simp [pin,atJet,jet]))
  have := V.prime
  obtain ⟨x,_,hx⟩ := Ideal.IsPrime.prod_mem_iff.mp ((V.prime.mem_or_mem hm).resolve_left hn)
  exact V.nonconstant _ hx
end Grid
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
theorem to_curve (f : Decoders) (z : K) (p : Series) :
    eval (atJet f z) (gen p) = toGeneric (eval (jet f z) p) := by
  have he : atJet f z = toGeneric ∘ jet f z := rfl
  rw [he,gen,eval_map,eval₂_comp]
structure Regular (V : Cloud f s H B ℓ) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cost : Limits H B B p
  diff : gen (pderiv none p) ∉ V.locus
def visible (f : Decoders) (s : Finset K) (q : Series) :=
  ∀ z ∈ s, ∃ n : ℕ, eval (jet f z) ((pderiv none)^[n] q) ≠ 0
theorem Grid.regular (V : Cloud f s H B ℓ) {q : Series}
    (hq : Limits H B B q) (hz : ∀ z ∈ s, eval (jet f z) q = 0)
    (hv : visible f s q) : ∃ p, Regular V p := by
  have h₀ : gen q ∈ V.locus := by
    apply V.identity (hq.mapped toGeneric) (e:=H*B) (mul_comm ..).le le_rfl
      (by have := V.above;omega)
    intro z h
    rw [to_curve,hz z (V.sub h),map_zero]
  obtain ⟨z,hz'⟩ := V.inhabited
  obtain ⟨n,hv'⟩ := hv z (V.sub hz')
  have hn : gen ((pderiv none)^[n] q) ∉ V.locus := by
    intro he
    have hh := V.on he hz'
    rw [to_curve] at hh
    exact hv' ((map_eq_zero_iff _ injGeneric).mp hh)
  by_contra! hnone
  apply hn
  clear hn hv'
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have hp (n : ℕ) : Limits H B B ((pderiv none)^[n] q) := by
      induction n with
      | zero => exact hq
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.pd none
    rw [Function.iterate_succ_apply']
    exact by_contra fun hn => hnone _ ⟨ih,hp n,hn⟩
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
theorem curve_zero (h : Regular V p) (hz : z ∈ V.labels) : eval (jet f z) p = 0 := by
  have hv := V.on h.zero hz
  rw [to_curve] at hv
  exact (map_eq_zero_iff _ injGeneric).mp hv
variable {g r n : ℕ}
def stride (_ : Axis) : Series := 0
theorem stride_cost (j : Axis) :
    WeightCap (fee 1 g r 0) (fee 1 g r 0 j) (stride j) := WeightCap.zero
def pivot (p : Series) := (pderiv none p)^2
def travel (h : WeightCap (fee 1 g r 0) n p) :=
  (Motion.implicitStep none stride_cost h).square
theorem follows (h : Regular V p) (hz : z ∈ V.labels) (hw : WeightCap (fee 1 g r 0) n p) :
    (travel hw).Path (jet f z) := by
  apply Motion.implicit_path none stride_cost hw _ (curve_zero h hz) rfl
  intro j hj
  cases j with
  | none => contradiction
  | some j => simp [stride,jet]
theorem travel_eq (hp : WeightCap (fee 1 g r 0) n p)
    {g' r' n' : ℕ} (hq : WeightCap (fee 1 g' r' 0) n' p) (q : Series) (m : ℕ) :
    (travel hp).follow q m = (travel hq).follow q m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Motion.follow,Motion.follow,ih];rfl
def traceJet (h : Regular V p) (m : ℕ) : Series :=
  (travel h.cost.label).follow (MvPolynomial.X none) m
theorem trace_cost (h : Regular V p) (m : ℕ) :
    Limits (1+m*(2*H)) (m*(2*B)) (m*(2*B)) (traceJet h m) := by
  let y : Series := MvPolynomial.X none
  have hY : Limits 1 0 0 y := Limits.label_var
  have ht : WeightCap (fee 1 0 1 0) (m*(2*B)) (traceJet h m) := by
    rw [traceJet,travel_eq _ h.cost.jets]
    simpa only [zero_add] using (travel h.cost.jets).follow_bound hY.jets m
  refine ⟨(travel h.cost.label).follow_bound hY.label m,ht,ht.decrease _ ?_⟩
  rintro (_|j)
  · exact le_rfl
  simp [fee];omega
theorem trace_value (h : Regular V p) (hz : z ∈ V.labels) (m : ℕ) :
    eval (jet f z) (traceJet h m) =
      eval (jet f z) (pivot p) ^ m * Polynomial.derivative^[m] (f z) := by
  rw [traceJet,Motion.follow_apply _ (follows h hz h.cost.label),eval_X]
  rfl
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
def gate (p : Series) := gen (pivot p)
def factor (p : Series) (f : Decoders) (z : K) :=
  eval (atJet f z) (gate p)
theorem gate_cost (h : Regular V p) : Limits (2*H) (2*B) (2*B) (gate p) := by
  exact Limits.mapped ((h.cost.pd none).pow 2) toGeneric
theorem gate_active (h : Regular V p) : gate p ∉ V.locus := by
  intro hm
  rw [gate,pivot,map_pow,pow_two] at hm
  exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem fac7 {m : ℕ} (hm : m < 2130706433) : (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
abbrev ReadCost (H B m : ℕ) (q : JetRing) :=
  Limits (m*(2*H)+1) (m*(2*B)+1) (m*(2*B)+1) q
def reader (h : Regular V p) (m j : ℕ) : JetRing :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate p ^ (m-j) * gen (traceJet h j))
theorem reader_cost (h : Regular V p) {m j : ℕ} (hj : j ≤ m) :
    ReadCost H B m (reader h m j) := by
  have hc := (trace_cost h j).mapped toGeneric
  refine ((((gate_cost h).pow (m-j)).mul hc).mono ?_ ?_ ?_).scal _
  · rw [add_comm 1,←add_assoc,←Nat.add_mul,Nat.sub_add_cancel hj]
  all_goals rw [←Nat.add_mul,Nat.sub_add_cancel hj];omega
theorem reader_apply (h : Regular V p) {m j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet f z) (reader h m j) =
      factor p f z ^ m * toGeneric (Polynomial.hasseDeriv j (f z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,to_curve,trace_value h hz,
    ←hasse_from_iterate (fac7 (hj.trans_lt hm)),map_mul,map_mul,map_pow,factor,gate,to_curve]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  ring
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
abbrev baseK : K →+* Generic := toGeneric.comp Polynomial.C
abbrev window (J : Finset I) := 131072 - J.card
theorem side_data (J : Finset I) (t : I) :
    ∃ (α : Fin (window J) → Generic) (β : ↥J → Generic),
      ∀ q : Polynomial K, q.natDegree ≤ 131071 →
        baseK (q.eval (P1.node t)) =
          (∑ j, α j * toGeneric (Polynomial.hasseDeriv j.val q)) +
            ∑ j, β j * baseK (q.eval (P1.node j.val)) := by
  let x : ↥J → Generic := fun j => baseK (P1.node j.val)
  have hi : Function.Injective x := fun i j he =>
    Subtype.ext (P1.node.injective (baseK.injective he))
  have hd (j : ↥J) : x j ≠ toGeneric Polynomial.X := fun he =>
    Polynomial.X_ne_C (P1.node j.val) (injGeneric he.symm)
  have hm : 131071 < window J + Fintype.card ↥J := by
    rw [Fintype.card_coe]; unfold window; omega
  obtain ⟨α,β,he⟩ := mixed_read hi hd hm (baseK (P1.node t))
  refine ⟨α,β,fun q hq => ?_⟩
  have h := he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
  simp only [x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
  simp only [baseK,centre_eval] at h
  exact h
def target (u : Words) (p : Series) (m : ℕ) (t : I) : JetRing :=
  gate p ^ m * (C (baseK (u 0 t)) + C (baseK (u 1 t)) * MvPolynomial.X (some 0))
theorem target_cost (h : Regular V p) (m : ℕ) (u : Words) (t : I) :
    ReadCost H B m (target u p m t) := by
  have h₀ : Limits 0 1 0 (C (baseK (u 0 t)) +
      C (baseK (u 1 t)) * MvPolynomial.X (some 0) : JetRing) :=
    (Limits.const _).add ((Limits.jet_var (0 : Fin 2)).scal _)
  exact (((gate_cost h).pow m).mul h₀).mono (by omega) le_rfl (by omega)
theorem target_apply (p : Series) (m : ℕ) (u : Words) (t : I)
    (z : K) (f : Decoders) :
    eval (atJet f z) (target u p m t) =
      factor p f z ^ m * baseK (u 0 t + z * u 1 t) := by
  rw [target,map_mul,map_pow,map_add,eval_C,map_mul,eval_X,eval_C,map_add,map_mul]
  change _ * (_ + _ * baseK z) = _
  rw [mul_comm (baseK (u 1 t))]
  rfl
def sharedHits (V : Cloud f s H B ℓ) (p : Series) (u : Words) :=
  common u f (V.live (gate p))
theorem sharedHits_lt (h : Regular V p) (hu : Family u f s) :
    (sharedHits V p u).card < 131072 := by
  have ha : V.live (gate p) ⊆ s := (filter_subset _ _).trans V.sub
  have ht := V.many (gate_cost h) (gate_active h)
  exact lt_of_not_ge fun hc => (by
    have hh := common_bound (hu.sub ha) hc
    omega)
theorem known_value (h : Regular V p) (hu : Family u f s)
    (t : ↥(sharedHits V p u)) (hz : z ∈ V.labels) :
    eval (atJet f z) (target u p (window (sharedHits V p u)) t.val) =
      factor p f z ^ window (sharedHits V p u) * baseK ((f z).eval (P1.node t.val)) := by
  rw [target_apply]
  by_cases hf : factor p f z = 0
  · have ht := sharedHits_lt h hu
    have hn : window (sharedHits V p u) ≠ 0 := by unfold window; omega
    rw [hf,zero_pow hn,zero_mul,zero_mul]
  have hz' : z ∈ V.live (gate p) := mem_filter.mpr ⟨hz,hf⟩
  have ht : err u f z t.val = 0 := (mem_filter.mp t.property).2 z hz'
  rw [sub_eq_zero.mp ht]
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
theorem read_test (h : Regular V p) (hu : Family u f s) (t : I) :
    ∃ q : JetRing, ReadCost H B (window (sharedHits V p u)) q ∧
      ∀ z ∈ V.labels, eval (atJet f z) q =
        factor p f z ^ window (sharedHits V p u) * baseK (err u f z t) := by
  let J := sharedHits V p u
  let m := window J
  have hm : m < 2130706433 := by unfold m window; omega
  obtain ⟨α,β,he⟩ := side_data J t
  let g := ∑ j : Fin m, C (α j) * reader h m j.val
  let r := ∑ j : ↥J, C (β j) * target u p m j.val
  have hg : ReadCost H B m g := Limits.sum fun j _ =>
    (reader_cost h j.isLt.le).scal _
  have hr : ReadCost H B m r := Limits.sum fun j _ =>
    (target_cost h m u j.val).scal _
  refine ⟨g+r-target u p m t,(hg.add hr).sub (target_cost h m u t),?_⟩
  intro z hz
  have hp : (f z).natDegree ≤ 131071 := by
    by_cases hq : f z = 0
    · simp [hq]
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hq).mpr (hu.deg z (V.sub hz)))
  rw [map_sub,map_add,target_apply,err,map_sub,mul_sub]
  refine congrArg (· - factor p f z ^ m * baseK (u 0 t + z * u 1 t)) ?_
  rw [he _ hp,mul_add,Finset.mul_sum,Finset.mul_sum]
  unfold g r
  rw [map_sum,map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro j _
    rw [map_mul,eval_C,reader_apply h j.isLt.le hm hz]
    exact mul_left_comm _ _ _
  · intro j _
    rw [map_mul,eval_C,known_value h hu j hz]
    exact mul_left_comm _ _ _
def meter (H B m : ℕ) := (2*m+1)*(H*B)
theorem proper_test (h : Regular V p) (hu : Family u f s) (t : I)
    (ht : t ∉ sharedHits V p u) :
    ∃ Q : ProductRing, Q.totalDegree ≤ meter H B (window (sharedHits V p u)) ∧ Q ∉ V.P ∧
      ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) Q = 0 := by
  obtain ⟨q,hq,hv⟩ := read_test h hu t
  obtain ⟨Q,hQ,hq'⟩ := lift_cost (H := H) (B := B) (e := meter H B (window (sharedHits V p u))) hq
    (by unfold meter; nlinarith only [V.scale.aux.2.2])
    (by unfold meter; nlinarith only [V.scale.aux.2.1]) V.c
  refine ⟨Q,hQ,?_,?_⟩
  · intro hP
    apply ht
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    obtain ⟨hz',hn⟩ := mem_filter.mp hz
    obtain ⟨x,hx,he⟩ := (mem_filter.mp hz').2
    have hm := (mem_filter.mp hx).2 Q hP
    rw [aeval_eq_eval,seg_eval,hq',eval_pull,he,hv z hz'] at hm
    exact (map_eq_zero_iff baseK baseK.injective).mp
      ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hn))
  · intro z hz x hx hi
    rw [seg_eval,hq',eval_pull,hx,hv z hz,(mem_filter.mp hi).2,map_zero,mul_zero]
end Koala73.Slices.PairSeed
end
end
