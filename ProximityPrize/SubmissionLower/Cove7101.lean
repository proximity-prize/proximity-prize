import ProximityPrize.SubmissionLower.Primary7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount7101
open Filtration.Third7101
open Power7101 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
namespace MereRidge7101
def edge : Scale 2 :=
  ⟨1,12,60,66,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem edge_room (hl : 72000000000000 ≤ u.card) : edge.room u.card := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, edge.wt i) hl)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  decide +kernel
theorem glen_margin {q : MvPolynomial (Fin 3) (Polynomial K)} (hg : Glen7101 r g t a) (hs : u ⊆ t) (hd : a ≤ 131072)
    (hne : q ≠ 0) (ht : q.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 q)
    (hv : ∀ z ∈ u, eval (jet g z) q = 0) : u.card < 72000000000000 := by
  by_contra! h
  exact hne (glen_sparseOn hg hs hd (edge_room h) (by decide)
    (MereCount7101.weight_cap ht hw (by decide)) hv)
end MereRidge7101
end Koala73.Slices.Orbit
end
/- LakeCove7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
structure Frame where
  wt : J → ℕ
  s : ℕ
  spos : 0 < s
  pos : ∀ i, 0 < wt i
  sz : ∀ i, wt i ≤ 10*s
  small : 10*s < 2130706433
  room : (227800*s)^3*3 < 137187514797812248 * ∏ i, wt i
namespace Frame
variable (W : Frame)
def cost (k : Fin 2) : J → ℕ := fun j => W.wt j * colour group k j
def budget := 227800 * W.s
def Bound {E : Type} [CommRing E] (n : ℕ) (p : Sail.Space E) : Prop :=
  ∀ k : Fin 2, WeightCap (W.cost k) n p
theorem wchar (i : J) : (W.wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (W.pos i) ((W.sz i).trans_lt W.small)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem color_cap (k : Fin 2) (i : J) : W.cost k i ≤ 10*W.s := by
  unfold cost colour
  split <;> simp [W.sz]
theorem lift_cost {p : Forms} (h : W.Bound n p) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ seg group Q = pull W.wt c p := by
  exact seg_lift (b := group) (fun i => WeightCap.power (h i) c)
end Frame
structure Grid (W : Frame) (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated W.budget (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project W.wt c x = atJet g z
end Koala73.Slices.Orbit.LakeCove7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame}
namespace Grid
variable (V : Grid W g t)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project W.wt V.c x = atJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project W.wt V.c x = atJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < W.budget := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < W.budget by have := W.spos; unfold Frame.budget; omega)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt : 1 < (W.budget : ℚ) := by
  exact_mod_cast (show 1 < W.budget by have := W.spos; unfold Frame.budget; omega)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos : 0 < (W.budget : ℚ) := by linarith [V.one_lt]
def floor : Ideal (Forms) := V.P.comap (lineLift group)
def locus : Ideal (Forms) := downstairs W.wt V.c V.floor
variable {p : Forms}
theorem identity (h : W.Bound n p) (he : n < W.budget) (hv : ∀ z ∈ V.labels, eval (atJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := W.lift_cost h V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull W.wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ W.pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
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
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (atJet g)
  apply hi y
  apply V.identity (n:=10*W.s)
  · intro k
    exact ((WeightCap.var _).mono (W.color_cap k i)).sub ((WeightCap.const _).mono (by omega))
  · unfold Frame.budget; have := W.spos; omega
  intro z hz
  have he : atJet g z = atJet g y := by funext l; simp [atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.LakeCove7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
structure Travel (W : Frame) where
  base : Series
  drift : Series
  step : J → Series
  low : W.Bound (2*W.s) base
  low' : W.Bound (2*W.s) drift
  costs : ∀ i j, WeightCap (W.cost i) (W.cost i j + 2*W.s) (step j)
namespace Travel
variable (M : Travel W)
def field (k : Fin 2) : Motion (W.cost k) (2*W.s) K :=
  ⟨M.base,M.drift,M.step,M.low k,M.low' k,M.costs k⟩
def reader (j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    Sail.gen ((M.field 0).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Fin 2) :
    (M.field 0).follow (MvPolynomial.X 0) j = (M.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) : W.Bound (10*W.s+j*(2*W.s)) (M.reader j) := by
  intro k
  rw [reader,M.free j k]
  exact (((M.field k).follow_bound (m:=10*W.s) ((WeightCap.var _).mono (W.color_cap k 0)) j).mapped _).scal _
theorem read_path (h : (M.field 0).Path (jet g z)) (j : ℕ) (hj : j ≤ 131072) :
    eval (atJet g z) (M.reader j) =
      eval (atJet g z) (Sail.gen M.base) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,Sail.to_curve,Motion.follow_apply _ h,eval_X,jet0,Sail.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
open Screen MereScreen7101
theorem costed (l : Slots71) :
    W.Bound (width71 (10*W.s) (2*W.s) l) (pack71 (Sail.gen M.base) M.reader l) := by
  cases l with
  | none => exact fun k => (M.low k).mapped _
  | some l => exact M.read_cost l.val
end Travel
end Koala73.Slices.Orbit.LakeCove7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
def move := MereRidge7101.stride (2 : J)
theorem move_eval (g : Decoders) (z : K) (j : J) (hne : j ≠ 2) :
    eval (jet g z) (move j) = Polynomial.derivative (jet g z j) := by
  have hh : MereRidge7101.curve (2 : J) g z = jet g z := by
    funext j
    rw [MereRidge7101.curve,ite_eq_left (show j.val ≤ (2 : J).val by exact Nat.le_of_lt_succ j.isLt)]
    rfl
  have h := MereRidge7101.stride_eval (2 : J) g z j hne
  rw [hh] at h
  exact h
structure Drive (W : Frame) (p q : Series) : Prop where
  gain : ∀ i, W.cost i 2 = 2 * W.cost i 1
  pace : ∀ i, W.cost i 1 ≤ 2*W.s
  base : ∀ i, WeightCap (W.cost i) (2*W.s-W.cost i 1) p
  far : ∀ i, WeightCap (W.cost i) (W.cost i 2+2*W.s) q
  last : (2:J) ∉ p.vars
namespace Drive
variable (h : Drive W p q)
include h
theorem shift (i : Fin 2) (j : J) :
    WeightCap (W.cost i) (W.cost i j + W.cost i 1) (move j) := by
  rw [move,MereRidge7101.stride]
  split
  next hj =>
    refine ((WeightCap.var (w:=W.cost i) _).scal _).mono ?_
    have he := h.gain i
    fin_cases j
    · exact Nat.le_add_left ..
    · change W.cost i 2 ≤ W.cost i 1 + W.cost i 1;omega
    · contradiction
  exact WeightCap.zero
theorem fee : W.Bound (2*W.s) (along move p) := by
  intro i
  have h₁ := h.base i
  apply ((h₁.via (dotC_support p)).mono (Nat.sub_le ..)).add
  apply WeightCap.sum
  intro j _
  exact (h₁.pd_mul j (h.shift i j)).mono (by have := h.pace i;omega)
def drive (h : Drive W p q) : Travel W where
  base := p
  drift := along move p
  step := fun j => if j=2 then q else p * move j
  low := fun i => (h.base i).mono (Nat.sub_le ..)
  low' := h.fee
  costs := by
    intro i j
    split
    next h₂ => subst j; exact h.far i
    exact ((h.base i).mul (h.shift i j)).mono (by have := h.pace i;omega)
theorem path (he : eval (jet g z) q =
    eval (jet g z) p * Polynomial.derivative (jet g z 2)) :
    ((drive h).field 0).Path (jet g z) := by
  constructor
  · apply MereRidge7101.along_at
    exact fun j hj => move_eval g z j (fun he => h.last (he ▸ hj))
  intro j
  change eval (jet g z) (if j=2 then q else p * move j) = eval (jet g z) p * _
  split
  next h₂ => subst j; exact he
  next h₂ => rw [map_mul,move_eval g z j h₂]
end Drive
end Koala73.Slices.Orbit.LakeCove7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad} {q : Series} {b w : ℕ}
structure Fraction (b w : ℕ) (p q : Series) : Prop where
  ne : p ≠ 0
  den : p.totalDegree ≤ b-1
  dlo : WeightCap Fin.val (w-3) p
  num : q.totalDegree ≤ b
  nlo : WeightCap Fin.val w q
def remainder (f : Quad) : Quad := f - MvPolynomial.X 3 * pderiv 3 f
theorem separate (ht : f.totalDegree ≤ b) (hb : b ≤ 48)
    (hw : WeightCap Fin.val w f) (hlo : 3 ≤ w) (hhi : w ≤ 4)
    (h : (3 : Fin 4) ∈ f.vars) :
    Fraction b w (shrink (pderiv 3 f)) (C (-3)*shrink (remainder f)) ∧
    ∀ (g : Decoders) (z : K), eval (MereRidge7101.jet g z) f = 0 →
      eval (jet g z) (C (-3)*shrink (remainder f)) =
        eval (jet g z) (shrink (pderiv 3 f)) * Polynomial.derivative (jet g z 2) := by
  have hd : pderiv 3 f ≠ 0 := fun he => absent (show f.totalDegree < 2130706433 by omega) he h
  have hp : (pderiv 3 f).totalDegree ≤ b-1 := total ((WeightCap.of_total ht).pd 3)
  have ht' : 0 < b := by
    by_contra! hz
    have h0 := degreeOf_le_totalDegree f 3
    exact (mem_vars_iff_degreeOf_ne_zero.mp h) (by omega)
  have hw' : WeightCap Fin.val (w-3) (pderiv 3 f) := hw.pd _
  have hn : (3 : Fin 4) ∉ (pderiv 3 f).vars :=
    low_index (hp.trans_lt (by omega)) hw' (show w-3 < (3 : Fin 4).val by change w-3 < 3;omega)
  have hd' : (remainder f).totalDegree ≤ b := by
    apply total
    exact (WeightCap.of_total ht).sub
      (((WeightCap.var _).mul (WeightCap.of_total hp)).mono (by omega))
  have hw'' : WeightCap Fin.val w (remainder f) :=
    hw.sub (((WeightCap.var _).mul hw').mono (by change 3+(w-3) ≤ w;omega))
  have hn' : (3 : Fin 4) ∉ (remainder f).vars := by
    apply absent (hd'.trans_lt (by omega))
    rw [remainder,map_sub,pderiv_mul,pderiv_X_self,pderiv_eq_zero_of_notMem_vars hn]
    ring
  constructor
  · refine ⟨?_,shrink_degree hp,shrink_weight hw',total ?_,(shrink_weight hw'').scal _⟩
    · intro he
      apply hd
      rw [←unshrink hn,he,map_zero]
    · exact (WeightCap.of_total (shrink_degree hd')).scal _
  intro g z hz
  have shrink_sail {p : Quad} (h : (3:Fin 4) ∉ p.vars) :
      eval (jet g z) (shrink p) = eval (MereRidge7101.jet g z) p := shrink_eval h g z
  rw [map_mul,eval_C,shrink_sail hn',shrink_sail hn,remainder,map_sub,map_mul,eval_X,hz]
  have hv : Polynomial.derivative (jet g z 2) = 3 * MereRidge7101.jet g z (3 : Fin 4) := by
    have h1 := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 2) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at h1
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at h1
    norm_num at h1
    exact h1
  rw [hv]
  ring
end Koala73.Slices.Orbit.LakeCove7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad} {q : Series} {b w : ℕ}
variable {W : Frame} {p : Series}
structure Price (W : Frame) (b w : ℕ) : Prop where
  gain : ∀ i, W.cost i 2 = 2 * W.cost i 1
  pace : ∀ i, W.cost i 1 ≤ 2*W.s
  x : ∀ j, W.cost 0 j ≤ W.wt 0 * 1
  y : ∀ j, W.cost 1 j ≤ W.wt 1 * j.val
  dx : W.wt 0 * (b-1) ≤ 2*W.s-W.cost 0 1
  dy : W.wt 1 * (w-3) ≤ 2*W.s-W.cost 1 1
  nx : W.wt 0 * b ≤ W.cost 0 2+2*W.s
  ny : W.wt 1 * w ≤ W.cost 1 2+2*W.s
  hi : b ≤ 48
  cap : w ≤ 4
  lo : 3 ≤ w
end Koala73.Slices.Orbit.LakeCove7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
variable {N : ℕ}
def allowsRest (W : Frame) (N : ℕ) : Prop :=
  W.budget^3 * 3 < N * ∏ i, W.wt i
def edgeRest : MereRidge7101.Scale 2 :=
  ⟨1,2,23,24,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem roomRest (hl : 1000000000000000 ≤ u.card) : edgeRest.room u.card := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, edgeRest.wt i) hl)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  decide +kernel
def restA : Frame :=
  ⟨![2,28,56],14,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem restA_price : Price restA 14 3 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,restA,Fin.ext_iff,J]
def restB : Frame :=
  ⟨![2,7,14],7,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem restB_price : Price restB 7 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,restB,Fin.ext_iff,J]
end Koala73.Slices.Orbit.LakeCove7101
end
end

