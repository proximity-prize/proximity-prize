-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart210

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
def curve (i : J) (g : Decoders) (z : K) (j : J) := if j.val ≤ i.val then jet g z j else 0
def stride (i j : J) : Series :=
  if h : j.val < i.val then
    C ((j.val + 1 : ℕ) : Polynomial K) * MvPolynomial.X (⟨j.val+1,by unfold J at *;omega⟩ : J)
  else 0
theorem stride_zero (i : J) : stride i i = 0 := by simp [stride]
theorem stride_eval (i : J) (g : Decoders) (z : K) (j : J) (ht : j ≠ i) :
    eval (curve i g z) (stride i j) = Polynomial.derivative (curve i g z j) := by
  by_cases he : j.val < i.val
  · simp only [stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
      show j.val+1 ≤ i.val by omega,he.le,ite_true]
    have hg := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
    exact hg.symm
  have hh : ¬ j.val ≤ i.val := fun hu => ht (Fin.ext (Nat.le_antisymm hu (by omega)))
  simp [stride,he,curve,hh]
theorem curve_eq {q : Series} (h : ∀ j ∈ q.vars, j.val ≤ i.val)
    (g : Decoders) (z : K) : eval (curve i g z) q = eval (jet g z) q := by
  refine hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext; intro r; simp
  intro j hj _
  simp [curve,h j hj]
theorem curve_zero (h : Regular V i p) (hz : z ∈ V.labels) : eval (curve i g z) p = 0 := by
  rw [curve_eq h.last]
  have hv := V.on h.zero hz
  rw [to_curve] at hv
  exact (map_eq_zero_iff _ injGeneric).mp hv
theorem stride_cost (k : Fin 2) (i j : J) : WeightCap (cost k) (cost k j + cost k i) (stride i j) := by
  rw [stride]
  split
  · refine ((WeightCap.var _).scal _).mono ?_
    rename_i he
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd he (by decide) | norm_num [cost,wt,group,colour,Fin.ext_iff]
  exact WeightCap.zero
def drive (h : Regular V i p) (k : Fin 2) : Motion (cost k) 18634 K where
  base := pderiv i p
  drift := 0
  vector := Motion.topStep i (stride i) p
  low := ((h.cap k).pd i).mono (Nat.sub_le ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      have ha : WeightCap (cost k) (18634 + cost k i) (along (stride i) p) := by
        apply (((h.cap k).via (dotC_support p)).mono (Nat.le_add_right ..)).add
        exact WeightCap.sum fun q _ => (h.cap k).pd_mul q (stride_cost k i q)
      exact ha.neg.mono (add_comm ..).le
    · have hw : cost k i ≤ 484 := by
        unfold cost colour
        split <;> simp [wsz]
      exact ((stride_cost k i j).mul ((h.cap k).pd i)).mono (by omega)
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
open Motion
theorem square_path (h : Regular V i p) (ht : z ∈ V.labels) :
    (drive h 0).square.Path (curve i g z) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := curve_zero h ht
  apply on_square
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def clamp (i : J) : Forms →ₐ[Generic] Forms :=
  aeval fun j => if j.val ≤ i.val then MvPolynomial.X j else 0
theorem clamp_price (i : J) {w : J → ℕ} {m : ℕ} {q : Forms}
    (h : WeightCap w m q) : WeightCap w m (clamp i q) := by
  refine h.substitute (clamp i).toRingHom ?_ ?_
  · intro c; change WeightCap w 0 (clamp i (C c))
    rw [clamp,aeval_C]; exact WeightCap.const _
  · intro j; change WeightCap w (w j) (clamp i (MvPolynomial.X j))
    rw [clamp,aeval_X]; split
    · exact WeightCap.var _
    · exact WeightCap.zero
theorem clamp_apply (i : J) (z : K) (f : Decoders) (q : Series) :
    eval (atJet f z) (clamp i (gen q)) = toGeneric (eval (curve i f z) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [clamp,gen]
  | add q r hq hr => rw [map_add,map_add,map_add,hq,hr,map_add,map_add]
  | mul_X q j hq =>
    rw [map_mul,map_mul,map_mul,hq,map_mul,map_mul,eval_X,gen,map_X,clamp,aeval_X]
    have h : atJet f z j = toGeneric (jet f z j) := by rfl
    unfold curve
    split <;> simp [h]
def gate (i : J) (p : Series) := gen ((pderiv i p)^2)
def factor (i : J) (p : Series) (g : Decoders) (z : K) := eval (atJet g z) (gate i p)
theorem gate_cost (h : Regular V i p) : Bound 37268 (gate i p) :=
  fun k => ((((h.cap k).pd i).mono (Nat.sub_le ..)).pow 2).mapped toGeneric
theorem gate_active (h : Regular V i p) : gate i p ∉ V.locus := by
  intro hm
  rw [gate,map_pow,pow_two] at hm
  exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem factor_eq (h : Regular V i p) (z : K) :
    toGeneric (eval (curve i g z) (drive h 0).square.base) = factor i p g z := by
  change toGeneric (eval (curve i g z) ((pderiv i p)^2)) = _
  rw [factor,gate,to_curve,map_pow,map_pow,map_pow,map_pow]
  have hv : ∀ j ∈ (pderiv i p).vars, j.val ≤ i.val := by
    intro j hj
    apply h.last
    rw [←vars_map_of_injective _ injGeneric] at hj ⊢
    rw [←pderiv_map] at hj
    exact partial_vars hj
  rw [curve_eq hv]
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
def traceJet (h : Regular V i p) (j : ℕ) : Series :=
  (drive h 0).square.follow (MvPolynomial.X 0) j
theorem trace_cost (h : Regular V i p) (j : ℕ) :
    Bound (18634+j*37268) (traceJet h j) :=
  by
    intro k
    have he : traceJet h j = (drive h k).square.follow (MvPolynomial.X 0) j := by
      unfold traceJet
      induction j with
      | zero => rfl
      | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
    rw [he]
    exact (drive h k).square.follow_bound (m := 18634) ((WeightCap.var 0).mono (by
      unfold cost colour;split <;> simp [wt])) j
theorem trace_value (h : Regular V i p) (j : ℕ) (hz : z ∈ V.labels) :
    toGeneric (eval (curve i g z) (traceJet h j)) =
      factor i p g z ^ j * toGeneric (Polynomial.derivative^[j] (g z)) := by
  have he : curve i g z 0 = g z := by simp [curve,jet0]
  rw [traceJet,Motion.follow_apply _ (square_path h hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader (h : Regular V i p) (m j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate i p ^ (m-j) * clamp i (gen (traceJet h j)))
theorem reader_cost (h : Regular V i p) {j : ℕ} (hj : j ≤ m) :
    Bound (18634+m*37268) (reader h m j) := by
  intro k
  have hc := (trace_cost h j k).mapped toGeneric
  refine ((((gate_cost h k).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
  omega
theorem reader_apply (h : Regular V i p) {j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet g z) (reader h m j) =
      factor i p g z ^ m * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  unfold factor
  ring
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
namespace Grid
variable (V : Cloud g t)
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ wpos]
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
end Grid
def live (V : Cloud g t) (i : J) (p : Series) :=
  V.labels.filter (fun z => factor i p g z ≠ 0)
theorem has_live (h : Regular V i p) : (live V i p).Nonempty := by
  by_contra hn
  refine gate_active h (V.identity (gate_cost h) (by decide) (fun z hz => ?_))
  by_contra he
  exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem varied (h : Regular V i p) (a₀ : K) :
    ∃ y ∈ live V i p, g y ≠ g a₀ := by
  by_contra! hn
  have hp (j : J) : MvPolynomial.X j - C (atJet g a₀ j) ∈ V.locus := by
    let q : Forms := MvPolynomial.X j - C (atJet g a₀ j)
    have hc : Bound 484 q := fun k =>
      ((WeightCap.var _).mono (by unfold cost colour;split <;> simp [wsz])).sub ((WeightCap.const _).mono (by decide))
    have he : gate i p * q ∈ V.locus := by
      apply V.identity (n := 37268+484) (fun k => (gate_cost h k).mul (hc k)) (by decide)
      intro y hy
      rw [map_mul]
      by_cases hf : factor i p g y = 0
      · exact mul_eq_zero_of_left hf _
      have hh := hn y (mem_filter.mpr ⟨hy,hf⟩)
      have hx : atJet g y = atJet g a₀ := by funext l;simp [atJet,jet,hh]
      unfold q
      rw [map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
    exact (V.prime.mem_or_mem he).resolve_left (gate_active h)
  have hs : zeroLocus Generic V.locus ⊆ {atJet g a₀} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    funext j
    simpa [sub_eq_zero] using hx _ (hp j)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.locus).mp
    ((Set.finite_singleton _).subset hs)
  exact V.dense.positive.ne' (V.dim_locus.symm.trans he)
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Screen
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem varying [Finite J] (hp : 0 < dim P) (x : K → J → Generic) :
    ∃ i : J, ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P := by
  by_contra! he
  choose f hf using he
  have hs : zeroLocus Generic P ⊆ {fun i => x (f i) i} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    funext i
    simpa [sub_eq_zero] using hy _ (hf i)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp
    ((Set.finite_singleton _).subset hs)
  exact hp.ne' he
end Koala73.Slices.Orbit.Screen
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
variable {m p d n E : ℕ} {q b : Polynomial (Polynomial (Polynomial F))} {s S : Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable {U : F[X]} {M A : ℕ} {f : F → F[X]}
structure ScaleCap (F : Type*) [Field F] [Fintype F] (p M n E e d : ℕ) : Prop where
  fac : M < p
  bound : 2*M*d ≤ n+2*E
  expr : M*(n+E)+M*E ≤ e+M*M*d
  characteristic : e < p
  large : e*(2*M) < Fintype.card F
theorem scale_bridge {M : ℕ} (hh : 2*M*d ≤ n+2*E)
    (he : M*(n+E)+M*E ≤ e+M*M*d) (hm : m ≤ M) :
    m*(n+E)+m*E ≤ e+m*m*d := by
  have hw : (M+m)*d ≤ n+2*E := (Nat.mul_le_mul_right _ (by omega : M+m ≤ 2*M)).trans hh
  have hz := Nat.mul_le_mul_left (M-m) hw
  zify [hm] at hz he ⊢
  linarith only [hz,he]
variable [Fintype F] [CharP F p]
theorem scale_bill (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n) (hu : U.natDegree ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hi : Top q s f d) : s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let P := board m S U q
  let v := fun z : F => (cert q m).map (evalRingHom z) = 0
  let a := s.filter v
  let b := s.filter fun z => ¬v z
  have ha : a.card ≤ (4*M+1)*H :=
    ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
  have hp : b.card*(A-d) ≤ 2*e*(2*M*H) := by
    by_cases hv : b.Nonempty
    · obtain ⟨z,hz'⟩ := hv
      have hz₀ : (cert q m).map (evalRingHom z) ≠ 0 := (mem_filter.mp hz').2
      obtain ⟨hdeg,hsep,_⟩ := spec_deg he hm hz₀
      have hP : P ≠ 0 := by
        have hw : specialize P z ≠ 0 := by
          rw [show P = board m S U q from rfl,read_board,← seed_eq]
          exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
        exact fun h => hw (by rw [h,specialize,Polynomial.map_zero])
      have hPx (i : ℕ) : (P.coeff i).natDegree ≤ e :=
        seed_graded (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
          (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
          (natDegree_map_le.trans hu) (scale_bridge hc.bound hc.expr hM) i
      have hPz (i : ℕ) : narrow (P.coeff i) (2*M*H) :=
        ((Size.deg F).lift.lift.up
          (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
      obtain ⟨hd,hx',hz''⟩ := split_bounds hP hPx hPz
      have hww : P.primPart.natDegree ≤ 2*M := by
        rw [natDegree_primPart]
        exact (seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
      apply total (isPrimitive_primPart P) hx' hz''
        ((Nat.mul_le_mul_left e hww).trans_lt hc.large)
      intro w hw
      obtain ⟨hw',hc'⟩ := mem_filter.mp hw
      obtain ⟨T,hT,hA,ht'⟩ := ht.rich w hw'
      obtain ⟨h₁,h₂⟩ := due (hM.trans_lt hc.fac) he hm hy
        (hd.trans_lt hc.characteristic) (show P = board m S U q from rfl) (z:=w) hc'
        hT ht' (hr w hw') (hi w hw' (by rwa [he]))
      exact ⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
    simp [not_nonempty_iff_eq_empty.mp hv]
  have hcard : a.card+b.card = s.card := card_filter_add_card_filter_not ..
  rw [← hcard,add_mul,add_comm,priceTag,add_mul]
  exact Nat.add_le_add (by rwa [mul_assoc (2*e)]) (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar
end
end
