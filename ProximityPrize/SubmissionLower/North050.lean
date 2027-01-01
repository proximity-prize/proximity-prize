import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.Localization.FractionRing
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.CropPole
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
/-!
A lower degree bound for the evaluation of a spanning family.

Write m = d - t and λ = n + k - 2T. Use the two Popov forms only
to order s ≤ m. A power of Y through degree m can be corrected
modulo the s-th power of the matching divisor by subtracting a
polynomial of degree at most s in Y. Expand the correction in the
Popov basis and discard the polynomial parts of its coefficients.
Those parts already evaluate to multiples of the divisor. What
remains has degree at infinity at most sλ after division. The
original power has the same bound as soon as mk ≤ s(T + λ).
The small Popov family and the corrected powers span, so this
shortening preserves all the linear systems used on the curve.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.Compression
open Polynomial
open scoped Polynomial Classical
variable {L : Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)

def Short (z : F) (b : ℕ) : Prop :=
  ∃ d v : L[X], d ≠ 0 ∧ v.natDegree ≤ d.natDegree + b ∧ ι d * z = ι v

variable {b c : ℕ} {u v : BaseField L}
theorem small {x : L[X]} (h : x.natDegree ≤ b) : Short (ι x) b :=
  ⟨1,x,one_ne_zero,by simpa using h,by simp⟩
theorem Short.mul (hu : Short u b) (hv : Short v c) : Short (u*v) (b+c) := by
  obtain ⟨x,y,hx,hy,hu⟩ := hu
  obtain ⟨z,w,hz,hw,hv⟩ := hv
  refine ⟨x*z,y*w,mul_ne_zero hx hz,?_,?_⟩
  · rw [natDegree_mul hx hz]
    exact natDegree_mul_le.trans (by omega)
  rw [map_mul,map_mul,←hu,←hv]
  ring
theorem Short.add (hu : Short u b) (hv : Short v b) : Short (u+v) b := by
  obtain ⟨x,y,hx,hy,hu⟩ := hu
  obtain ⟨z,w,hz,hw,hv⟩ := hv
  refine ⟨x*z,y*z+x*w,mul_ne_zero hx hz,?_,?_⟩
  · rw [natDegree_mul hx hz]
    exact natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  rw [map_mul,map_add,map_mul,map_mul,←hu,←hv]
  ring
theorem Short.sub (hu : Short u b) (hv : Short v b) : Short (u-v) b := by
  rw [sub_eq_add_neg]
  obtain ⟨d,w,hd,hw,hv⟩ := hv
  exact hu.add ⟨d,-w,hd,by rwa [natDegree_neg],by rw [mul_neg,hv,map_neg]⟩
theorem Short.poly {x : L[X]} (h : Short (ι x) b) : x.natDegree ≤ b := by
  obtain ⟨d,w,hd,hw,h⟩ := h
  rw [← map_mul] at h
  have he : d*x=w := IsFractionRing.injective L[X] F h
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rw [←he,natDegree_mul hd hx] at hw
  omega

theorem decompose (z : F) : ∃ q : L[X], Short (z-ι q) 0 := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective L[X] z
  have hn := nonZeroDivisors.ne_zero hy
  have hv : ι y ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr hn
  refine ⟨x / y,y,x % y,hn,natDegree_le_of_degree_le ?_,?_⟩
  · rw [Nat.add_zero]
    exact (degree_mod_lt _ hn).le.trans degree_le_natDegree
  rw [mul_sub,mul_div_cancel₀ _ hv,← map_mul,←map_sub]
  exact congrArg ι (by rw [sub_eq_iff_eq_add,EuclideanDomain.mod_add_div])


variable {ι₀ : Type*}
structure Evaluations (L : Type*) [Field L] (ι₀ : Type*) where
  use : ι₀ → Poly4 L →ₐ[BaseField L] BaseField L
  root : ι₀ → L[X]
  nonzero : ∀ i, root i ≠ 0

def Evaluations.atP (a : Evaluations L ι₀) (i : ι₀) (p : U) : F :=
  a.use i p / ι (a.root i)
def Evaluations.vanish (a : Evaluations L ι₀) (p : U) : Prop :=
  ∀ i, ∃ q : L[X], a.atP i p = ι q
def Evaluations.ready (a : Evaluations L ι₀) (h : ℕ) (p : U) : Prop :=
  a.vanish p ∧ ∀ i, Short (a.atP i p) h

variable {a : Evaluations L ι₀} {p q : Poly4 L} {h : ℕ}
@[simp] theorem eval_sum (a : Evaluations L ι₀) (i : ι₀) (p q : U) :
    a.atP i (p+q) = a.atP i p + a.atP i q := by simp [Evaluations.atP,add_div]
@[simp] theorem eval_sub (a : Evaluations L ι₀) (i : ι₀) (p q : U) :
    a.atP i (p-q) = a.atP i p - a.atP i q := by simp [Evaluations.atP,sub_div]
@[simp] theorem eval_smul (a : Evaluations L ι₀) (i : ι₀) (p : U) (x : F) :
    a.atP i (x • p) = x * a.atP i p := by simp [Evaluations.atP,smul_eq_mul,mul_div_assoc]
theorem Evaluations.vanish.add (hp : a.vanish p) (hq : a.vanish q) : a.vanish (p+q) := by
  intro i
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x+y,by rw [eval_sum,hx,hy,map_add]⟩
theorem Evaluations.vanish.sub (hp : a.vanish p) (hq : a.vanish q) : a.vanish (p-q) := by
  intro i
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x-y,by rw [eval_sub,hx,hy,map_sub]⟩
theorem Evaluations.vanish.smul (hp : a.vanish p) (x : L[X]) : a.vanish (ι x • p) := by
  intro i
  obtain ⟨y,hy⟩ := hp i
  exact ⟨x*y,by rw [eval_smul,hy,map_mul]⟩
theorem vzero : a.vanish 0 := fun _ => ⟨0,by simp [Evaluations.atP]⟩
theorem szero : Short (0:F) h := ⟨1,0,one_ne_zero,by simp,by simp⟩

theorem shorten {S : Set U} (hS : ∀ x ∈ S, a.ready h x)
    (hp : p ∈ Submodule.span F S) :
    ∃ r ∈ Submodule.span F S, a.vanish r ∧ ∀ i, Short (a.atP i (p-r)) h := by
  suffices hh : ∀ c : F, ∃ r ∈ Submodule.span F S, a.vanish r ∧
      ∀ i, Short (a.atP i (c • p-r)) h from by simpa using hh 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    intro c
    obtain ⟨q,hq⟩ := decompose c
    refine ⟨ι q • x,Submodule.smul_mem _ _ (Submodule.subset_span hx),
      (hS x hx).1.smul q,fun i => ?_⟩
    rw [←sub_smul,eval_smul]
    simpa using hq.mul ((hS x hx).2 i)
  | zero =>
    intro c
    exact ⟨0,Submodule.zero_mem _,vzero,fun i => by simpa [Evaluations.atP] using
      (szero (L:=L) (h:=h))⟩
  | add x y _ _ hx hy =>
    intro c
    obtain ⟨p,hp,hp',hp''⟩ := hx c
    obtain ⟨q,hq,hq',hq''⟩ := hy c
    refine ⟨p+q,Submodule.add_mem _ hp hq,hp'.add hq',fun i => ?_⟩
    rw [smul_add,add_sub_add_comm,eval_sum]
    exact (hp'' i).add (hq'' i)
  | smul b x _ hx =>
    intro c
    rw [← mul_smul]
    exact hx (c*b)

local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)
def pairs (v w : L[X] × L[X]) (s : ℕ) : Finset U :=
  (shiftedIndex s 0 0 0).image (shiftedGen v w s 0)

def powers (L : Type*) [Field L] (d : ℕ) : Set (Poly4 L) :=
  {u | ∃ i ≤ d, u = (MvPolynomial.X 0)^i}
theorem base_coeff (x : L[X]) (i : ℕ) :
    linFormY (1,-x) ^ i = (Y-MvPolynomial.C (ι x))^i := by
  simp [linFormY,sub_eq_add_neg]
theorem pairs_span {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0) (s : ℕ) :
    Submodule.span F (pairs r t s : Set U) = Submodule.span F (powers L s) := by
  have he : (pairs ((1,0) : L[X] × L[X]) (0,1) s : Set U) = powers L s := by
    ext x
    rw [pairs,Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,j,k,l⟩,hi,rfl⟩
      simp only [mem_shiftedIndex,Nat.sub_zero] at hi
      have : j = 0 := by omega
      have : k = 0 := by omega
      have : l = 0 := by omega
      subst j k l
      exact ⟨i,hi.1,by simp [shiftedGen,linFormY]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(i,0,0,0),by simp [mem_shiftedIndex,hi],by simp [shiftedGen,linFormY]⟩
  rw [←he,pairs,pairs,shiftedGen_span_eq_support4Cap_span hd (Nat.zero_le _)]
  exact (shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) (Nat.zero_le s)).symm

theorem shift_in_span (x : L[X]) {i s : ℕ} (hi : i ≤ s) :
    (Y - MvPolynomial.C (ι x))^i ∈ Submodule.span F (powers L s) := by
  rw [← pairs_span (r:=(1,-x)) (t:=(0,1)) (by simp)]
  have he : shiftedGen (1,-x) (0,1) s 0 (i,0,0,0) = (Y-MvPolynomial.C (ι x))^i := by
    simp [shiftedGen,linFormY,sub_eq_add_neg]
  exact Submodule.subset_span (Finset.mem_image.mpr
    ⟨_,by simp [mem_shiftedIndex,hi],he⟩)

theorem poly_eval (a : Evaluations L ι₀) {p : U}
    (hp : ∀ i, ∃ y, a.use i p = ι (a.root i * y)) : a.vanish p := by
  intro i
  obtain ⟨y,hy⟩ := hp i
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i)
  exact ⟨y,by simp [Evaluations.atP,hy,hn]⟩

theorem shift_vanish {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s j : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s) (hj : s ≤ j) (c : L[X]) :
    a.vanish (ι c • ((Y-MvPolynomial.C (ι x))^j)) := by
  apply poly_eval
  intro i
  obtain ⟨w,hw⟩ := (hx i).trans (pow_dvd_pow (f i-x) hj)
  have he : a.use i (MvPolynomial.C (ι x)) = ι x := (a.use i).commutes _
  refine ⟨w*c,?_⟩
  rw [←mul_assoc,←hw,map_mul,map_pow,map_sub,map_smul,smul_eq_mul,map_pow,map_sub,ha,he,mul_comm]


theorem bin_shift {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s) (n : ℕ) :
    ∃ z ∈ Submodule.span F (powers L s), a.vanish (Y^n-z) := by
  let c : ℕ → L[X] := fun j => x^(n-j)*n.choose j
  let term : ℕ → U := fun j => ι (c j) • ((Y-MvPolynomial.C (ι x))^j)
  have he : Y^n = ∑ j ∈ Finset.range (n+1), term j := by
    conv => lhs; arg 1; rw [←sub_add_cancel Y (MvPolynomial.C (ι x))]
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [term,c,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_natCast,map_pow]
    ring
  rw [he]
  generalize Finset.range (n+1) = t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simpa using (vzero (a:=a))⟩
  | @insert j t hj ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    rw [Finset.sum_insert hj]
    by_cases hj : s ≤ j
    · exact ⟨z,hz,by rw [add_sub_assoc]; exact (shift_vanish ha hx hj (c j)).add hz'⟩
    · exact ⟨term j+z,Submodule.add_mem _ (Submodule.smul_mem _ _
        (shift_in_span x (le_of_not_ge hj))) hz,by rwa [add_sub_add_left_eq_sub]⟩

theorem correct {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s)
    {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0)
    (hs : ∀ z ∈ pairs r t s, a.ready h z)
    (n : ℕ) (hn : ∀ i, Short (a.atP i (Y^n)) h) :
    ∃ z ∈ Submodule.span F (powers L s), a.ready h (Y^n-z) := by
  obtain ⟨z,hz,hz'⟩ := bin_shift ha hx n
  rw [←pairs_span hd] at hz
  obtain ⟨v,hv,hv',hv''⟩ := shorten (S:=(pairs r t s : Set U)) hs hz
  refine ⟨z-v,?_,?_,?_⟩
  · rw [←pairs_span hd]
    exact Submodule.sub_mem _ hz hv
  · convert hz'.add hv' using 1
    ring
  intro i
  rw [eval_sub]
  exact (hn i).sub (hv'' i)

theorem compressed_powers {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s m : ℕ} (hm : s ≤ m) (hx : ∀ i, a.root i ∣ (f i-x)^s)
    {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0)
    (hs : ∀ z ∈ pairs r t s, a.ready h z)
    (hn : ∀ n ≤ m, ∀ i, Short (a.atP i (Y^n)) h) :
    ∃ B : Finset U, (∀ z ∈ B, a.ready h z) ∧
       Submodule.span F (B : Set U) = Submodule.span F (powers L m) := by
  let G := pairs r t s
  have he : Submodule.span F (G : Set U) = Submodule.span F (powers L s) := pairs_span hd _
  have aux (i : Fin (m+1)) := correct ha hx hd hs i.val (hn i.val (by omega))
  choose z hz hy using aux
  let H : Fin (m+1) → U := fun i => Y^i.val-z i
  let B := G ∪ Finset.univ.image H
  refine ⟨B,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact hs p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hy i

  apply le_antisymm
  · have hs' : Submodule.span F (powers L s) ≤ Submodule.span F (powers L m) := by
      apply Submodule.span_mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,hi.trans hm,rfl⟩
    apply Submodule.span_le.mpr
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · apply hs'
      rw [←he]
      exact Submodule.subset_span hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.val,by omega,rfl⟩) (hs' (hz i))
  have hs' : Submodule.span F (powers L s) ≤ Submodule.span F (B : Set U) := by
    rw [←he]
    exact Submodule.span_mono fun p hp => Finset.mem_union_left _ hp
  apply Submodule.span_le.mpr
  rintro p ⟨i,hi,rfl⟩
  let j : Fin (m+1) := ⟨i,by omega⟩
  have hj : H j ∈ Submodule.span F (B : Set U) := Submodule.subset_span
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  exact (sub_add_cancel (Y^i) (z j)) ▸ (Submodule.add_mem _ hj (hs' (hz j)) :
    Y^i-z j+z j ∈ Submodule.span F (B : Set U))


def tailset (L : Type*) [Field L] (t u w : ℕ) : Finset (Poly4 L) :=
  (shiftedIndex t t u w).image (shiftedGen (1,0) (0,1) t t)

theorem span_mul {S : Set U} (N : Submodule F U) (x : U)
    (hx : ∀ q ∈ S, q*x ∈ N) (p : U) (hp : p ∈ Submodule.span F S) : p*x ∈ N := by
  induction hp using Submodule.span_induction with
  | mem q hq => exact hx _ hq
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact N.add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact N.smul_mem c hy

theorem product_span {d t u w : ℕ} (htd : t ≤ d)
    {B : Finset U} (hB : Submodule.span F (B : Set U) = Submodule.span F (powers L (d-t))) :
    Submodule.span F (Finset.image₂ (· * ·) B (tailset L t u w) : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0) := by
  rw [←shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) htd]
  apply le_antisymm <;> apply Submodule.span_le.mpr

  · intro p hp
    obtain ⟨z,hz,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
    obtain ⟨⟨a,r,j,l⟩,ha,rfl⟩ := Finset.mem_image.mp hb
    simp only [mem_shiftedIndex] at ha
    have h : a = 0 := by omega
    subst a
    have hz' : z ∈ Submodule.span F (powers L (d-t)) := hB ▸ Submodule.subset_span hz
    refine span_mul _ _ ?_ _ hz'
    rintro q ⟨i,hi,rfl⟩
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨(i,r,j,l),mem_shiftedIndex.mpr ⟨hi,ha.2⟩,by simp [shiftedGen,linFormY,mul_assoc]⟩)
  intro p hp
  obtain ⟨⟨i,r,j,l⟩,hi,rfl⟩ := Finset.mem_image.mp hp
  have hc := mem_shiftedIndex.mp hi
  have hi' : Y^i ∈ Submodule.span F (B : Set U) := by
    rw [hB]
    exact Submodule.subset_span ⟨i,hc.1,rfl⟩
  let v : U := shiftedGen (1,0) (0,1) t t (0,r,j,l)
  have hv : v ∈ tailset L t u w := Finset.mem_image.mpr
    ⟨(0,r,j,l),mem_shiftedIndex.mpr ⟨Nat.zero_le _,hc.2⟩,rfl⟩
  rw [show shiftedGen ((1,0) : L[X] × L[X]) (0,1) d t (i,r,j,l) = Y^i * v by
    simp [v,shiftedGen,linFormY,mul_assoc]]
  exact span_mul _ _ (fun q hq => Submodule.subset_span
    (Finset.mem_image₂.mpr ⟨q,hq,v,hv,rfl⟩)) _ hi'


theorem ready_of_eval {p : U} (a : Evaluations L ι₀)
    (hp : ∀ i, ∃ y : L[X], a.use i p = ι (a.root i * y) ∧ y.natDegree ≤ h) :
    a.ready h p := by
  refine ⟨poly_eval a fun i => ?_,fun i => ?_⟩
  · obtain ⟨y,hy,_⟩ := hp i
    exact ⟨y,hy⟩
  obtain ⟨y,hy,hd⟩ := hp i
  exact ⟨a.root i,a.root i*y,a.nonzero i,natDegree_mul_le.trans (Nat.add_le_add_left hd _),by
    simp [Evaluations.atP,hy,(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
      (a.nonzero i)]⟩

theorem Evaluations.ready.unwrap (hp : a.ready h p) (i : ι₀) :
    ∃ y : L[X], a.use i p = ι (a.root i * y) ∧ y.natDegree ≤ h := by
  obtain ⟨y,hy⟩ := hp.1 i
  refine ⟨y,?_,Short.poly (hy ▸ hp.2 i)⟩
  rw [map_mul,mul_comm]
  exact (div_eq_iff ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
    (a.nonzero i))).mp hy

def jet (f : L[X]) (z : F) : U →ₐ[F] F :=
  MvPolynomial.aeval ![ι f,ι f.derivative,ι (hasseDeriv 2 f),z]

theorem tail_jet {t u w k : ℕ} (p : U) (hp : p ∈ tailset L t u w)
    (f : L[X]) (hf : f.natDegree ≤ k) (z : F) :
    ∃ q : L[X], jet f z p = ι q ∧ q.natDegree ≤ k*t := by
  obtain ⟨⟨a,r,j,l⟩,ha,rfl⟩ := Finset.mem_image.mp hp
  simp only [mem_shiftedIndex] at ha
  have h : a = 0 := by omega
  subst a
  refine ⟨f^r * f.derivative^j * (hasseDeriv 2 f)^l,?_,?_⟩
  · exact (shiftedGen_aeval_jet (1,0) (0,1) t t (0,r,j,l) f z).trans (by simp)
  have hj : f.derivative.natDegree ≤ k := by have := natDegree_derivative_le f; omega
  have hl : (hasseDeriv 2 f).natDegree ≤ k := by have := hasseDeriv2_natDegree_le f; omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add_right natDegree_mul_le _).trans
  rw [natDegree_pow,natDegree_pow,natDegree_pow]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left r hf) (Nat.mul_le_mul_left j hj))
     (Nat.mul_le_mul_left l hl)).trans
  rw [←add_mul,←add_mul,mul_comm]
  exact Nat.mul_le_mul_left k ha.2.1

variable {n k T : ℕ} {node word : Fin n → L}

theorem compressed {s d t u w : ℕ} (hnode : Function.Injective node)
    (B : PopovBasis k node word) (hge : T ≤ rowWt k B.a)
    (htd : t ≤ d) (hs : s ≤ d-t) (hks : (d-t)*k ≤ s*(T+(n+k-2*T))) :
    ∃ M : Finset U, (Submodule.span F (M : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ {S : Finset (Fin n)}, T ≤ S.card → ∀ {f : L[X]}, f.natDegree ≤ k →
      (∀ i ∈ S, f.eval (node i) = word i) → ∀ (z : F) (p : U), p ∈ M →
        ∃ q : L[X], jet f z p = ι (subVanishPoly node S ^ s * q) ∧
          q.natDegree ≤ (n+k-2*T)*s+k*t := by
  let I := {v : Finset (Fin n) × L[X] × F // T ≤ v.1.card ∧ v.2.1.natDegree ≤ k ∧
    ∀ i ∈ v.1, v.2.1.eval (node i) = word i}
  let a : Evaluations L I :=
    ⟨fun i => jet i.val.2.1 i.val.2.2,fun i => subVanishPoly node i.val.1 ^ s,
      fun i => pow_ne_zero _ (subVanishPoly_ne_zero _ _)⟩
  let f : I → L[X] := fun i => i.val.2.1
  have ha (i : I) : a.use i Y = ι (f i) := by simp [a,jet,f]
  have hx (i : I) : a.root i ∣ (f i-B.W)^s := by
    refine pow_dvd_pow_of_dvd (subVanishPoly_dvd_of_eval_eq_zero hnode ?_) s
    intro j hj
    rw [Polynomial.eval_sub,B.W_eval,show (f i).eval (node j) = word j from i.property.2.2 j hj,sub_self]
  have hb (p : U) (hp : p ∈ pairs B.a B.b s) : a.ready ((n+k-2*T)*s) p := by
    apply ready_of_eval
    intro v
    obtain ⟨⟨i,r,j,l⟩,hi,rfl⟩ := Finset.mem_image.mp hp
    have hc := mem_shiftedIndex.mp hi
    obtain ⟨q,hq,hq'⟩ := B.branchB_shifted_term_factor hnode hge v.property.1
      v.property.2.1 v.property.2.2 (d:=s) (t:=0) hc.1 hc.2.1
    refine ⟨q,?_,by simpa using hq'⟩
    exact (shiftedGen_aeval_jet B.a B.b s 0 (i,r,j,l) (f v) v.val.2.2).trans (congrArg ι hq)
  have hn (j : ℕ) (hj : j ≤ d-t) (i : I) : Short (a.atP i (Y^j)) ((n+k-2*T)*s) := by
    refine ⟨a.root i,(f i)^j,a.nonzero i,?_,?_⟩
    · change _ ≤ (subVanishPoly node i.val.1 ^ s).natDegree + _
      rw [natDegree_pow,natDegree_pow,subVanishPoly_natDegree]
      apply (Nat.mul_le_mul hj i.property.2.1).trans
      apply hks.trans
      rw [mul_add,mul_comm s (n+k-2*T)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ i.property.1) _
    rw [Evaluations.atP,map_pow (a.use i),ha,map_pow ι (f i),mul_comm]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i))
  obtain ⟨G,hG,hG'⟩ := compressed_powers ha hs hx B.det_ne_zero hb hn
  refine ⟨Finset.image₂ (· * ·) G (tailset L t u w),product_span htd hG',?_⟩
  intro S hS g hg hm z p hp
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_image₂.mp hp
  let i : I := ⟨(S,g,z),hS,hg,hm⟩
  obtain ⟨x,hx,hx'⟩ := (hG _ hb).unwrap i
  obtain ⟨y,hy,hy'⟩ := tail_jet c hc g hg z
  refine ⟨x*y,?_,natDegree_mul_le.trans (Nat.add_le_add hx' hy')⟩
  rw [map_mul,hy,←mul_assoc,map_mul]
  exact congrArg (· * ι y) hx

end Koala7014.ShiftedBasis.Compression
end

set_option linter.all false
set_option Elab.async false
/-!
Interpolation using a set of decoders of minimum total overlap.

For m+1 selected decoders, Cauchy–Schwarz bounds the sum of pairwise
overlaps from below. Exchanging a selected decoder with any outside
decoder cannot decrease that sum. This forces a large common divisor
in the evaluations of the Lagrange basis at every outside decoder.
On the selected decoders the evaluations have only one nonzero entry.
In either case dividing by the common factor leaves a short family.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.Compression
open Polynomial Finset
open scoped Polynomial Classical
variable {L α : Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)

abbrev Bucket := Finset (Fin 262144)

def shared (A : α → Bucket) (x y : α) := (A x ∩ A y).card
def load (A : α → Bucket) (s : Finset α) (x : α) := ∑ y ∈ s, shared A x y
def energy (A : α → Bucket) (s : Finset α) := ∑ x ∈ s, load A s x

variable {A : α → Bucket} {s Γ : Finset α} {x : α} {m : ℕ}

theorem shared_comm (A : α → Bucket) (x y : α) : shared A x y = shared A y x := by
  rw [shared,shared,inter_comm]

theorem energy_insert (hx : x ∉ s) (h : (A x).card = 178363) :
    energy A (insert x s) = 178363+2*load A s x+energy A s := by
  unfold energy load
  rw [sum_insert hx,sum_insert hx]
  have hs : shared A x x = 178363 := by simp [shared,h]
  simp_rw [sum_insert hx]
  rw [sum_add_distrib,hs]
  have hsym : ∑ y ∈ s, shared A y x = ∑ y ∈ s, shared A x y :=
    sum_congr rfl fun y _ => shared_comm A y x
  rw [hsym]
  ring

theorem energy_lower (h : ∀ i ∈ s, (A i).card = 178363) :
    s.card*(s.card*121358) ≤ energy A s := by
  let f (i : α) (j : Fin 262144) := if j ∈ A i then (1:ℕ) else 0
  let g (j : Fin 262144) := ∑ i ∈ s, f i j
  have ha : ∑ j, g j = s.card*178363 := by
    unfold g
    rw [sum_comm]
    have he (i) (hi : i ∈ s) : ∑ j, f i j = 178363 := by simp [f,h i hi]
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
  have hb : ∑ j, g j ^ 2 = energy A s := by
    simp only [sq,g,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    have he (j) : f l j * f i j = if j ∈ A i ∩ A l then 1 else 0 := by
      by_cases hj : j ∈ A i <;> simp [f,hj]
    rw [sum_congr rfl (fun j _ => he j),sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]
    rfl
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 262144 => (1:ℕ)) g
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,ha,hb] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℕ)<262144 by decide)
  nlinarith only [hc,sq_nonneg s.card]

/-- At minimum energy no exchange reduces the overlap. -/
theorem balanced_family (A : α → Bucket) (h : ∀ i ∈ Γ, (A i).card = 178363)
    (hs : m+1 ≤ Γ.card) :
    ∃ s ⊆ Γ, s.card = m+1 ∧ ∀ z ∈ Γ, z ∉ s →
      s.card*121358 ≤ 178363 + load A s z := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (energy A) (powersetCard_nonempty.mpr hs)
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  refine ⟨s,hsub,hc,fun z hz hzs => ?_⟩
  have hle (i) (hi : i ∈ s) : load A s i ≤ 178363 + load A s z := by
    have hn : z ∉ s.erase i := fun e => hzs (mem_of_mem_erase e)
    have h₀ := hmin (insert z (s.erase i)) (mem_powersetCard.mpr
      ⟨insert_subset hz ((erase_subset i s).trans hsub),by
        rw [card_insert_of_notMem hn,card_erase_of_mem hi,hc]; omega⟩)
    have h₁ := energy_insert (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
    rw [insert_erase hi] at h₁
    rw [h₁,energy_insert hn (h z hz)] at h₀
    have e (x) : load A (s.erase i) x + shared A x i = load A s x :=
      sum_erase_add _ _ hi
    have e' : shared A i i = 178363 := by simp [shared,h i (hsub hi)]
    have := e i
    have := e z
    omega
  have ht := (energy_lower (A:=A) fun i hi => h i (hsub hi)).trans
    (sum_le_card_nsmul s _ _ hle)
  rw [smul_eq_mul] at ht
  exact le_of_mul_le_mul_left ht (by omega)

def cardPoly (v : α → F) (s : Finset α) (i : α) : U :=
  ∏ j ∈ s.erase i, (Y-MvPolynomial.C (v j))

theorem cardPoly_mem (v : α → F) (s : Finset α) :
    (∏ j ∈ s, (Y-MvPolynomial.C (v j))) ∈ Submodule.span F (powers L s.card) := by
  induction s using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨0,by simp,by simp⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    let V := Submodule.span F (powers L (t.card+1))
    have step {p : U} (hp : p ∈ Submodule.span F (powers L t.card)) :
        (Y-MvPolynomial.C (v i))*p ∈ V := by
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨j,hj,rfl⟩ := hp
        rw [sub_mul,←pow_succ',←MvPolynomial.smul_eq_C_mul]
        exact V.sub_mem (Submodule.subset_span ⟨j+1,by omega,rfl⟩)
          (V.smul_mem _ (Submodule.subset_span ⟨j,by omega,rfl⟩))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact V.smul_mem a hx
    exact step ih

theorem cards_span {v : α → F} (hv : Set.InjOn v s) (hc : s.card = m+1) :
    Submodule.span F (s.image (cardPoly v s) : Set U) = Submodule.span F (powers L m) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    simpa [cardPoly,card_erase_of_mem hi,hc] using cardPoly_mem v (s.erase i)
  rintro p ⟨i,hi,rfl⟩
  have hd : (Polynomial.X^i : Polynomial F).degree < (s.card : WithBot ℕ) := by
    rw [degree_X_pow,hc]
    exact_mod_cast (show i<m+1 by omega)
  let φ : Polynomial F →ₐ[F] U := Polynomial.aeval Y
  have hv' : (Y:U)^i = φ (Polynomial.X^i) := by simp [φ]
  rw [hv',Lagrange.eq_interpolate hv hd,Lagrange.interpolate_apply,map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_mul,Lagrange.basis,map_prod]
  simp only [Lagrange.basisDivisor,map_mul,map_sub,prod_mul_distrib]
  rw [←mul_assoc]
  simp only [φ,Polynomial.aeval_C,Polynomial.aeval_X,MvPolynomial.algebraMap_eq]
  rw [←map_prod,←map_mul,←MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem (cardPoly v s) hj))

variable {k : ℕ}

theorem clear_common {D W : L[X]} (hd : D ≠ 0) (hw : W ≠ 0) (h : D.natDegree = 178363)
    (hh : (m+1)*121358 ≤ 178363 + W.natDegree) :
    ∃ g : L[X], ∀ p : L[X], W ∣ D*p → p.natDegree ≤ m*k →
      ∃ q, p = g*q ∧ q.natDegree ≤ (k-121358)*m + 235368 := by
  let c := GCDMonoid.gcd W D
  obtain ⟨g,hg⟩ : c ∣ W := gcd_dvd_left W D
  have hn : c ≠ 0 := left_ne_zero_of_mul (hg ▸ hw)
  have hn' : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hw)
  have hcg : W.natDegree = c.natDegree + g.natDegree := by rw [hg,natDegree_mul hn hn']
  have hc : c.natDegree ≤ 178363 := (natDegree_le_of_dvd (gcd_dvd_right W D) hd).trans h.le
  refine ⟨g,fun p hp he => ?_⟩
  have hq : W ∣ c*p := dvd_gcd_mul_iff_dvd_mul.mpr hp
  rw [hg] at hq
  obtain ⟨q,hq⟩ := (mul_dvd_mul_iff_left hn).mp hq
  refine ⟨q,hq,?_⟩
  by_cases hq' : q=0
  · simp [hq']
  rw [hq,natDegree_mul hn' hq'] at he
  have hr : m*k ≤ (k-121358)*m + 121358*m := by
    rw [←add_mul,mul_comm m]
    exact Nat.mul_le_mul_right m (by omega)
  omega

theorem jet_card (v : α → L[X]) (i : α) (s : Finset α) (f : L[X]) (z : F) :
    jet f z (cardPoly (fun i => ι (v i)) s i) = ι (∏ j ∈ s.erase i, (f-v j)) := by
  simp [jet,cardPoly]

theorem point_factor (v : α → L[X]) {i : α} (hi : i ∈ s) (z : F) :
    ∃ g : L[X], ∀ j ∈ s, ∃ q : L[X],
      jet (v i) z (cardPoly (fun i => ι (v i)) s j) = ι (g*q) ∧ q.natDegree ≤ 0 := by
  refine ⟨∏ l ∈ s.erase i, (v i-v l),fun j hj => ?_⟩
  rw [jet_card]
  by_cases h : i = j
  · subst j
    exact ⟨1,by simp⟩
  refine ⟨0,?_,by simp⟩
  rw [prod_eq_zero (mem_erase.mpr ⟨h,hi⟩) (sub_self _),mul_zero]

variable {v : α → L[X]} {node word : Fin 262144 → L}

theorem shared_factor (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178363)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k)
    (hs : s ⊆ Γ) (hc : s.card = m+1) {i : α} (hi : i ∈ Γ)
    (hu : s.card*121358 ≤ 178363 + load A s i) (z : F) :
    ∃ g : L[X], ∀ j ∈ s, ∃ q : L[X],
      jet (v i) z (cardPoly (fun i => ι (v i)) s j) = ι (g*q) ∧
        q.natDegree ≤ (k-121358)*m+235368 := by
  let D := subVanishPoly node (A i)
  let f (j : α) := subVanishPoly node (A i ∩ A j)
  let W := ∏ j ∈ s, f j
  have hf (j : α) (_ : j ∈ s) : f j ≠ 0 := subVanishPoly_ne_zero _ _
  have dw : W.natDegree = load A s i := by
    unfold W
    rw [natDegree_prod s f hf]
    simp only [f,subVanishPoly_natDegree,load,shared]
  have dd : D.natDegree = 178363 := by simp only [D,subVanishPoly_natDegree,hA i hi]
  obtain ⟨g,hg⟩ := clear_common (k:=k) (m:=m) (show D ≠ 0 from subVanishPoly_ne_zero _ _)
    (show W ≠ 0 from prod_ne_zero_iff.mpr hf) dd (by rwa [dw,←hc])
  have hd (j) (hj : j ∈ s) : f j ∣ v i - v j := by
    refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl => ?_
    rw [Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
  refine ⟨g,fun j hj => ?_⟩
  have hvg : f j ∣ D := by
    unfold f D subVanishPoly
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
  have hw : W ∣ D * ∏ l ∈ s.erase j, (v i - v l) := by
    unfold W
    rw [←mul_prod_erase s f hj]
    exact mul_dvd_mul hvg (prod_dvd_prod_of_dvd _ _ fun l hl => hd l (mem_of_mem_erase hl))
  have hl : (∏ l ∈ s.erase j, (v i - v l)).natDegree ≤ m*k := by
    apply (natDegree_prod_le _ _).trans
    have hu := sum_le_card_nsmul (s.erase j) (fun l => (v i-v l).natDegree) k
      (fun l hl => natDegree_sub_le _ _ |>.trans
        (max_le (hk i hi) (hk l (hs (mem_of_mem_erase hl)))))
    rwa [card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at hu
  obtain ⟨q,hq,hq'⟩ := hg _ hw hl
  exact ⟨q,by rw [jet_card,hq],hq'⟩

/-- Each basis element omits one of the selected polynomials. On an outside
label all products share the overlap factors, up to one copy of its locator.
At a selected label only one of the products can be nonzero. -/
theorem balanced_powers (m : ℕ) (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178363)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) = Submodule.span F (powers L m)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121358)*m+235368 := by
  have ht := IsFractionRing.injective L[X] F
  by_cases h : m+1 ≤ Γ.card
  · obtain ⟨s,hs,hc,hgood⟩ := balanced_family A hA h
    have hin : Set.InjOn (fun i => ι (v i)) s :=
      fun i hi j hj hij => hv (hs hi) (hs hj) (ht hij)
    refine ⟨_,cards_span hin hc,fun i hi z => ?_⟩
    by_cases hi' : i ∈ s
    · obtain ⟨g,hg⟩ := point_factor v hi' z
      refine ⟨g,fun p hp => ?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      obtain ⟨q,hq,hl⟩ := hg j hj
      exact ⟨q,hq,le_trans hl (Nat.zero_le _)⟩
    obtain ⟨g,hg⟩ := shared_factor hn hA he hk hs hc hi (hgood i hi hi') z
    refine ⟨g,fun p hp => ?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hg j hj
  obtain ⟨s,hs,hc⟩ := Infinite.exists_superset_card_eq (Γ.image v) (m+1)
    (card_image_le.trans (by omega))
  have hin : Set.InjOn (fun x : L[X] => ι x) s := ht.injOn
  refine ⟨_,cards_span hin hc,fun i hi z => ?_⟩
  obtain ⟨g,hg⟩ := point_factor (fun x : L[X] => x) (hs (mem_image_of_mem v hi)) z
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq,hl⟩ := hg j hj
  exact ⟨q,hq,le_trans hl (Nat.zero_le _)⟩

theorem balanced {d t u w : ℕ} (htd : t ≤ d)
    (hn : Function.Injective node) (hA : ∀ i ∈ Γ, 178363 ≤ (A i).card)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121358)*(d-t)+235368+k*t := by
  choose! A' hs hc using fun i hi => exists_subset_card_eq (hA i hi)
  obtain ⟨B,hB,huse⟩ := balanced_powers (d-t) hn hc
    (fun i hi j hj => he i hi j (hs i hi hj)) hv hk
  refine ⟨_,product_span (u:=u) (w:=w) htd hB,fun i hi z => ?_⟩
  obtain ⟨g,hg⟩ := huse i hi z
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
  obtain ⟨q,hq,h₀⟩ := hg a ha
  obtain ⟨r,hr,h₁⟩ := tail_jet _ hb _ (hk i hi) z
  refine ⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
  rw [map_mul,hq,hr,←map_mul,mul_assoc]

end Koala7014.ShiftedBasis.Compression
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- QuartzBase -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
abbrev XField:=RatFunc L
abbrev Law:=MvPolynomial (Fin 4) XField
def jetDegree:Law→ℕ:=weightedTotalDegree ![1,1,0,0]
def physical(H:Polynomial K):XField:=algebraMap (Polynomial L) XField (liftPoly H)
def seed(z:K):XField:=RatFunc.C (algebraMap K L z)
def point(g:Decoders)(z:K):Fin 4→XField:=
 ![physical (g z),physical (Polynomial.derivative (g z)),seed z,seed (σ z)]
theorem physical_injective:Function.Injective physical:=by
 intro f g h
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact RatFunc.algebraMap_injective L h
theorem seed_injective:Function.Injective seed:=by
 intro x y h
 exact(algebraMap K L).injective (RatFunc.C.injective h)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
structure Input(r:I→K) (g:Decoders) (t:Finset K) (B V:Polynomial K)
  (F:Decoders)(a:ℕ)(w:K):Prop extends Chord r g t B V F a w where
 hits:∀z∈t,178363≤(marks r (g z)).card
 lower:a+980≤B.natDegree
 upper:B.natDegree≤a+5433
theorem Input.degree71(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (g z).natDegree≤136504:=by
 have h₀:=h.degree z hz
 have h₁:=h.upper
 omega
theorem Input.fixedL(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (liftPoly (g z)).map (frobenius L K1.p)=liftPoly (g z):=by
 rw[←K1_14.twist_lift]
 exact congrArg liftPoly (h.fixed z hz)
theorem Input.value_inj(h:Input r g t B V F a w):
  Set.InjOn (fun z=>point g z 0) t:=by
 intro x hx y hy he
 exact h.inj hx hy (physical_injective he)
def properCost(x b:ℕ):=(6*(9*b+1)*(2*x-1)+b-1)/b+4
def unbalanced(x A b:ℕ):ℕ:=
 properCost x b^3*b*A*(A+b)+2130706433*(A+b)*(2*b+1) +
  10^12+8*200200^2*x*b
inductive Fee:ℕ→ℕ→ℕ→ℕ→ Prop
| cubic {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤18):
  Fee x a b (397*10^12)
| cubic20 {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤20):
  Fee x a b (401*10^12)
| cubic30 {x a b:ℕ} (hx:x≤3) (ha:a≤750) (hb:b≤30):
  Fee x a b (1055*10^12)
| quartic {a b:ℕ} (ha:a≤500) (hb:b≤5):
  Fee 4 a b (1476*10^12)
| quartic20 {a b:ℕ} (ha:a≤500) (hb:b≤20):
  Fee 4 a b (9737*10^12)
| quartic30 {a b:ℕ} (ha:a≤750) (hb:b≤30):
  Fee 4 a b (23663*10^12)
| uneven {x a b A B:ℕ} (hx:3≤x) (hX:x≤6) (ha:a≤A)
  (hA:A≤30000)(hb:b≤B)(hB:B≤30)(hne:B<a):
  Fee x a b (unbalanced x A B)
def Counts(g:Decoders)(Γ:Finset K)(H:Law):Prop:=
 ∀z∈Γ,eval (point g z) H=0
def Direct:Prop:=
 ∀{r:I→K} {g:Decoders} {t:Finset K} {B V:Polynomial K} {F:Decoders}
  {a:ℕ}{w:K}{Γ:Finset K}{H:Law}{N:ℕ},
  Input r g t B V F a w→Γ⊆t→Irreducible H→degreeOf 1 H=1 →
  0<degreeOf 2 H→0<degreeOf 3 H →
  Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N→ Counts g Γ H→Γ.card≤N
end
/- QuartzNodes -/
section
open Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def SplitAt(r:I→K)(g:Decoders)(Γ:Finset K)(e:ℕ):Prop:=
 ∀i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card≤e ∨
  (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card≤e
theorem Input.mark_difference(h:Input r g t B V F a w)
  {z y:K}(hz:z∈t)(hy:y∈t)(hne:z≠y):
  41859≤(marks r (g z) \ marks r (g y)).card:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (h.inj hz hy he))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 have hdeg:=hp.trans ((Polynomial.natDegree_sub_le ..).trans
  (max_le (h.degree71 hz) (h.degree71 hy)))
 have ha:=h.hits z hz
 have hs:=card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
 omega
theorem disagreement_sum(r:I→K)(g:Decoders)(Γ:Finset K):
  ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card =
   ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
    (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card:=by
 let s (i:I) (z:K):Prop:=Polynomial.eval (P1.node i) (g z)=r i
 have hs (z y:K):(marks r (g z) \ marks r (g y)).card =
   ∑i:I,if s i z∧ ¬ s i y then 1 else 0:=by
  rw[←card_filter]
  exact congrArg Finset.card (by ext i;simp only[marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
 simp_rw [hs]
 conv_lhs=>
  enter [2,z]
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 have hm (z:K):(∑y∈Γ,if s i z∧ ¬ s i y then 1 else 0) =
   if s i z then (Γ.filter fun y=> ¬ s i y).card else 0:=by
  by_cases h:s i z
  · simp only[h,true_and,↓reduceIte,←card_filter]
  · simp[h]
 simp_rw [hm]
 rw[sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.dichotomy_compare(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}
  (he:2*e≤Γ.card)(hd:SplitAt r g Γ e):
  41859*(Γ.card*(Γ.card-1))≤262144*(e*(Γ.card-e)):=by
 have hlo:41859*(Γ.card*(Γ.card-1)) ≤
   ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card:=by
  calc
   _= ∑z∈Γ, ∑_y∈Γ.erase z,41859:=by
    have h1:∀z∈Γ, ∑_y∈Γ.erase z,41859=(Γ.card-1)*41859:=by
     intro z hz
     rw[sum_const,card_erase_of_mem hz,smul_eq_mul]
    rw[sum_congr rfl h1,sum_const,smul_eq_mul]
    ring
   _≤_:=by
    refine sum_le_sum fun z hz=> ?_
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
    refine sum_le_sum fun y hy=> ?_
    exact h.mark_difference (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
 rw[disagreement_sum] at hlo
 have hhi: ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
   (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card ≤
   262144*(e*(Γ.card-e)):=by
  calc
   _≤ ∑_:I,e*(Γ.card-e):=by
    refine sum_le_sum fun i _=> ?_
    let c:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card
    let d:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card
    have hsum:c+d=Γ.card:=card_filter_add_card_filter_not _
    have hquad:∀x y:ℕ,x+y=Γ.card→x≤e→x*y≤e*(Γ.card-e):=by
     intro x y hxy hxe
     have hy:y=Γ.card-x:=by omega
     rw[hy]
     zify [show x≤Γ.card by omega,show e≤Γ.card by omega]
     nlinarith
    rcases hd i with h1|h2
    · exact hquad c d hsum h1
    · rw[mul_comm]
      exact hquad d c (by omega) h2
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 exact hlo.trans hhi
theorem Input.lt_seven(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}(he:1≤e)
  (hd:SplitAt r g Γ e):Γ.card<7*e:=by
 by_contra! hlarge
 have hcmp:7*e*(Γ.card-e)≤Γ.card*(Γ.card-1):=Nat.mul_le_mul hlarge (by omega)
 have hpos:0<e*(Γ.card-e):=Nat.mul_pos he (by omega)
 have hval:=(Nat.mul_le_mul_left 41859 hcmp).trans (h.dichotomy_compare hΓ (by omega) hd)
 rw[mul_assoc 7] at hval
 omega
end
/- QuartzPacket -/
section
open Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
namespace Curve
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala6971.Order2 (hasse2)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.ShiftedBasis (shiftedGen)
structure Model where
 word:I→K
 overhead:ℤ
 shift:K
def Model.label(M:Model)(z:K):=z-M.shift
structure Agrees where
 support:Finset I
 agreement:178363≤ support.card
structure Mark(M:Model) (S:Polynomial K) where
 bad:Agrees
 scalar_degree:S=0∨(S.natDegree:ℤ)≤(131072:ℤ)-1+M.overhead
 scalar_hits:∀i∈bad.support,S.eval (P1.node i)=M.word i
structure Family(M:Model) (Γ:Finset K) where
 scalar:Decoders
 mark:∀z∈Γ,Mark M (scalar z)
 distinct:Set.InjOn scalar Γ
def model(r:I→K)(h:ℕ):Model:=⟨r,h,0⟩
def fromInput(h:Input r g t B V F a w):Family (model r (B.natDegree-a)) t where
 scalar:=g
 mark z hz:=
  { bad:=⟨marks r (g z),h.hits z hz⟩
    scalar_degree:=by
     right
     have h₀:=h.degree z hz
     have h₁:=h.lower
     simp only[model]
     omega
    scalar_hits:=fun i hi=>(Finset.mem_filter.mp hi).2 }
 distinct:=h.inj
structure Keep where
 first:Bool
 second:Bool
def full:Keep:=⟨true,true⟩
def first:Keep:=⟨true,false⟩
def value:Keep:=⟨false,false⟩
def Admissible(keep:Keep)(L0:Cap4):Prop:=
 (keep.first=true∨L0.2.1=0)∧(keep.second=true∨L0.2.2.1=0)
def selectedJet(keep:Keep)(M:Model){Γ:Finset K}
  (F:Family M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,if keep.first then ι sL.derivative else 0,if keep.second then ι (hasse2 sL) else 0,
  ι (Polynomial.C (algebraMap K L (M.label γ)))]
def jetPoint(M:Model){Γ:Finset K}(F:Family M Γ)(γ:K):=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem eval_shift_selected(keep:Keep)(M:Model)
  {Γ:Finset K}(F:Family M Γ)(γ:K)(a b:L[X]×L[X])(d t:ℕ)
  (idx:ℕ×ℕ×ℕ×ℕ)(hc:(keep.first=true∨idx.2.2.1=0) ∧
   (keep.second=true∨idx.2.2.2=0)):
  MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen a b d t idx) =
   MvPolynomial.aeval (jetPoint M F γ) (shiftedGen a b d t idx):=by
 rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
  simp[selectedJet,jetPoint,shiftedGen,Koala7014.ShiftedBasis.linFormY,h₁,h₂]
end Curve
end
end Quartz71
end
/- QuartzZero -/
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace Quartz71.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Bezoutian4Cap7014
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap_finite)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
lemma double_count_lt_seven_mul_7014 {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136504)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178363 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 41859 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136504 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136504 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 136504 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178363 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (nodeL i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : 41859 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 41859 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41859 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41859 = (N - 1) * 41859 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 41859 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 41859 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 41859 * (7 * a * (N - a)) = 293013 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5433)
  {L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 178363 (131071+M.overhead.toNat) L0 C)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (FiberX L (CurveK4 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.cap_pos;simp[Support4Cap];omega
 have hpoleY_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤poleDiv4Cap hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,poleDiv4Cap,poleDivOfSet_apply]
  have hm:=(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  one_le_deg_poleDiv4Cap hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.deg_mono _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>liftPoly (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136504:=fun γ hγ=>by
  dsimp only[s_of,liftPoly]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 let nodeL:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178363≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.mark γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,liftPoly,nodeL,wordL]
   rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  exact le_trans B.agreement (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←evalFX_X3 hC];exact hv_z γ hγ
  rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end Quartz71.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
namespace Quartz71.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma fieldHom_injective{E₁ E₂:Type*} [Field E₁][Field E₂](f:E₁ →+* E₂):
  Function.Injective f:=fun a b h=>by
 by_contra hne
 have h1:=congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
 rw[map_mul,map_sub,map_one,h,sub_self,zero_mul] at h1
 exact zero_ne_one h1
lemma exists_finPlace_of_jetPoint{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)
  (pt:Fin 4→BaseField)
  (hpt_vanish:∀f∈C,MvPolynomial.aeval pt f=0)
  (zL:L)(hpt3:pt 3=algebraMap (Polynomial L) BaseField (Polynomial.C zL)):
  ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
   v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ∧
   (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
   (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
    (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
     (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)))<1):=by
 let ev:Poly4 →+* BaseField:=(MvPolynomial.aeval pt).toRingHom
 have hev_congr:∀p q:Poly4,evalFX hC p=evalFX hC q→ev p=ev q:=fun p q hEq=>by
  have hsub:p-q∈C:=by
   rw[←ker_evalFX hC,RingHom.mem_ker,map_sub,hEq,sub_self]
  have h0:ev (p-q)=0:=hpt_vanish (p-q) hsub
  rw[map_sub] at h0
  exact sub_eq_zero.mp h0
 let A:Subring (FiberX L (CurveK4 C hC)):=(evalFX hC).range
 let φ_pt:A →+* BaseField:=
  { toFun:=fun x=>ev x.2.choose
    map_one':=by
     have hEq:evalFX hC (1:A).2.choose=evalFX hC 1:=by
      rw[(1:A).2.choose_spec,map_one];rfl
     rw[hev_congr _ 1 hEq,map_one]
    map_mul':=fun x y=>by
     have hEq:evalFX hC (x*y).2.choose=evalFX hC (x.2.choose*y.2.choose):=by
      rw[(x*y).2.choose_spec,map_mul,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_mul]
    map_zero':=by
     have hEq:evalFX hC (0:A).2.choose=evalFX hC 0:=by
      rw[(0:A).2.choose_spec,map_zero];rfl
     rw[hev_congr _ 0 hEq,map_zero]
    map_add':=fun x y=>by
     have hEq:evalFX hC (x+y).2.choose=evalFX hC (x.2.choose+y.2.choose):=by
      rw[(x+y).2.choose_spec,map_add,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_add] }
 have hφ_eval:∀p:Poly4,φ_pt ⟨evalFX hC p,⟨p,rfl⟩⟩=ev p:=fun p=>
  hev_congr _ p (⟨p,rfl⟩:∃q,evalFX hC q=evalFX hC p).choose_spec
 let I:Ideal A:=RingHom.ker φ_pt
 have hI_ne_top:I≠ ⊤ := fun htop=>by
  have h1:(1:A)∈I:=by rw[htop];trivial
  rw[RingHom.mem_ker,map_one] at h1
  exact one_ne_zero h1
 obtain⟨V,hA_le_V,hI_nonunits⟩:=
  Ideal.image_subset_nonunits_valuationSubring (K:=FiberX L (CurveK4 C hC)) I hI_ne_top
 have hPoly4_V:∀p:Poly4,evalFX hC p∈V:=fun p=>hA_le_V ⟨p,rfl⟩
 have hRF_V:∀r:RatFunc L,algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r∈V:=
  fun r=>by
   have hEq:algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r =
     evalFX hC (MvPolynomial.C (baseFieldEquivRatFunc.symm r)):=by
    rw[evalFX_C,AlgEquiv.apply_symm_apply]
   rw[hEq];exact hPoly4_V _
 have hsub_nonunits:∀p:Poly4,
   evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
     (baseFieldEquivRatFunc (MvPolynomial.aeval pt p))∈V.nonunits:=fun p=>by
  let q:Poly4:=p-MvPolynomial.C (MvPolynomial.aeval pt p)
  have hq_eq:evalFX hC q =
    evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
     (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)):=by
   dsimp only[q];rw[map_sub,evalFX_C]
  rw[←hq_eq]
  refine hI_nonunits ⟨⟨evalFX hC q,⟨q,rfl⟩⟩, ?_,rfl⟩
  show φ_pt ⟨evalFX hC q,⟨q,rfl⟩⟩=0
  rw[hφ_eval q]
  change MvPolynomial.aeval pt (p-MvPolynomial.C (MvPolynomial.aeval pt p))=0
  rw[map_sub,MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
 have hbase_zL:baseFieldEquivRatFunc (pt 3)=RatFunc.C zL:=by
  rw[hpt3,baseFieldEquivRatFunc_algebraMap];rfl
 have hz_nonunits:
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)∈V.nonunits:=by
  have h:=hsub_nonunits (MvPolynomial.X (3:Fin 4))
  rwa[evalFX_X3 hC,MvPolynomial.aeval_X,hbase_zL] at h
 have hz_diff_ne:
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)≠0:=by
  have hrew:
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (RatFunc.X-RatFunc.C (RatFunc.C zL)):=by
   rw[map_sub];congr 1
  rw[hrew]
  refine(map_ne_zero_iff _
   (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr ?_
  rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
  exact(map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
   (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
 have hV_ne_top:V≠ ⊤ := fun htop=>by
  have hlt1:V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))<1:=hz_nonunits
  have hinvV:(algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹∈V:=by
   rw[htop];trivial
  have hinv_le1:V.valuation
    (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹≤1:=
   V.valuation_le_one ⟨_,hinvV⟩
  have hmul:=mul_le_mul' (le_refl (V.valuation
   (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)))) hinv_le1
  rw[←map_mul,mul_inv_cancel₀ hz_diff_ne,map_one,mul_one] at hmul
  exact not_le_of_gt hlt1 hmul
 obtain⟨P,hP_eq,_⟩:=
  SurfaceInter7000.exists_unique_place_of_valuationSubring (C:=RatFunc L)
   (L:=FiberX L (CurveK4 C hC)) V hRF_V hV_ne_top
 cases hP_case:P with
 | inr w=>
  exfalso
  have hz_in_V:
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (RatFunc.X:RatFunc (RatFunc L))∈V:=by
   rw[←evalFX_X3 hC];exact hPoly4_V (MvPolynomial.X 3)
  rw[←hP_eq,hP_case,Valuation.mem_valuationSubring_iff] at hz_in_V
  have hX0:
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (RatFunc.X:RatFunc (RatFunc L))≠0:=
   (map_ne_zero_iff _
    (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr
    RatFunc.X_ne_zero
  have hp:=congr_arg (fun D:Divisor (RatFunc L) (FiberX L (CurveK4 C hC))=>D (Sum.inr w))
   (poleDivElem_X (F:=RatFunc L) (K:=FiberX L (CurveK4 C hC)))
  rw[poleDivElem_apply hX0,poleDivX_inr] at hp
  have hram:=Place.ramificationIdx_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
  change 1≤w.asIdeal.ramificationIdx (InftyRing (RatFunc L)) at hram
  have hord_neg:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
    (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X)<0:=by omega
  rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w) hX0,
   ←WithZero.exp_zero,WithZero.exp_le_exp] at hz_in_V
  omega
 | inl v=>
  rw[hP_case] at hP_eq
  have hval_le_iff:
    ∀x:FiberX L (CurveK4 C hC),v.valuation (FiberX L (CurveK4 C hC)) x≤1↔x∈V:=
   fun x=>by rw[←hP_eq];exact(Valuation.mem_valuationSubring_iff _ x).symm
  have hval_lt_of_nonunits:∀x:FiberX L (CurveK4 C hC),
    x∈V.nonunits→v.valuation (FiberX L (CurveK4 C hC)) x<1:=fun x hx=>by
   have hxV:x∈V:=V.nonunits_subset hx
   have hle:v.valuation (FiberX L (CurveK4 C hC)) x≤1:=(hval_le_iff x).mpr hxV
   refine lt_of_le_of_ne hle fun heq=> ?_
   have hx0:x≠0:=fun h0=>by rw[h0,map_zero] at heq;exact zero_ne_one heq
   have hinvV:x⁻¹∈V:=(hval_le_iff x⁻¹).mp (by rw[map_inv₀,heq,inv_one])
   have hlt1:V.valuation x<1:=hx
   have hinv_le1:V.valuation x⁻¹≤1:=V.valuation_le_one ⟨x⁻¹,hinvV⟩
   have hmul:=mul_le_mul' (le_refl (V.valuation x)) hinv_le1
   rw[←map_mul,mul_inv_cancel₀ hx0,map_one,mul_one] at hmul
   exact not_le_of_gt hlt1 hmul
  have hunder:v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]):=by
   have hirr:Irreducible (Polynomial.X-Polynomial.C (RatFunc.C zL):(RatFunc L)[X]):=
    Polynomial.irreducible_X_sub_C (RatFunc.C zL)
   have hmax:(Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:
     Set (RatFunc L)[X])).IsMaximal:=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
   have hmem:Polynomial.X-Polynomial.C (RatFunc.C zL)∈v.asIdeal.under (RatFunc L)[X]:=by
    rw[Ideal.mem_comap, ←v.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
      (K:=FiberX L (CurveK4 C hC))]
    change v.valuation (FiberX L (CurveK4 C hC))
     (algebraMap (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC))
      (algebraMap (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK4 C hC)))
       (Polynomial.X-Polynomial.C (RatFunc.C zL))))<1
    rw[←IsScalarTower.algebraMap_apply (RatFunc L)[X]
     (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC)),map_sub]
    have hXeq:algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) Polynomial.X =
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X:=by
     rw[IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
      (FiberX L (CurveK4 C hC))]
     rfl
    have hCeq:
      algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) (Polynomial.C (RatFunc.C zL)) =
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL):=
     (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
      (FiberX L (CurveK4 C hC)) (RatFunc.C zL)).symm
    rw[hXeq,hCeq]
    exact hval_lt_of_nonunits _ hz_nonunits
   have hle:Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ≤
     v.asIdeal.under (RatFunc L)[X]:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
   have hne_top:v.asIdeal.under (RatFunc L)[X]≠ ⊤ := fun htop=>
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
     (show(1:O_fin (RatFunc L) (FiberX L (CurveK4 C hC)))∈v.asIdeal from by
      have h1:(1:(RatFunc L)[X])∈v.asIdeal.under (RatFunc L)[X]:=by
       rw[htop];trivial
      simpa using h1) isUnit_one)
   exact(hmax.eq_of_le hne_top hle).symm
  exact⟨v,hunder,fun p=>(hval_le_iff _).mpr (hPoly4_V p),
   fun p=>hval_lt_of_nonunits _ (hsub_nonunits p)⟩
lemma toFX_aeval_Xk{K':Type*} [Field K'][Algebra L K']
  [Algebra (K0Field L) K'][IsScalarTower L (K0Field L) K'](p:Polynomial L):
  toFX L K' (Polynomial.aeval (R:=L) (Xk L K') p) =
   algebraMap (RatFunc L) (FiberX L K') (algebraMap (Polynomial L) (RatFunc L) p):=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  congr 1
  · rw[IsScalarTower.algebraMap_apply L (K0Field L) K'];rfl
lemma residue_eq_aeval_of_place_val_lt{K':Type*} [Field K'][Algebra L K']
  [Algebra (K0Field L) K'][IsScalarTower L (K0Field L) K']
  [FiniteDimensional (K0Field L) K'][Algebra.IsSeparable (K0Field L) K']
  (S:SmoothProjSurface L K')(hnoX:NoBasePt S (Xk L K'))
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D })
  (x:K')(p:Polynomial L)
  (hx_le:Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D) (toFX L K' x)≤1)
  (hlt:Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
   (toFX L K' x-algebraMap (RatFunc L) (FiberX L K') (algebraMap L[X] (RatFunc L) p))<1):
  ∃(hxD:x∈D.1.1) (hXD:Xk L K'∈D.1.1),
   IsLocalRing.residue D.1.1 ⟨x,hxD⟩ =
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p:=by
 have hxD:x∈D.1.1:=by
  have hsub:=horizPrimeDivEquivPlace_subring S hnoX D
  have hm:x∈dvrValuationSubring D.1.1:=by rw[hsub];exact hx_le
  exact hm
 have hXD:Xk L K'∈D.1.1:=by
  have h:=D.2 (RatFunc.X:RatFunc L)
  rwa[baseHomX_X] at h
 refine⟨hxD,hXD, ?_⟩
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have haeval_val:(Polynomial.aeval (R:=L) aX p).1=Polynomial.aeval (R:=L) (Xk L K') p:=
  (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
 have hdiff_in_D:x-Polynomial.aeval (R:=L) (Xk L K') p∈D.1.1:=by
  rw[←haeval_val];exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
 have hdiff_max:
   (⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)∈IsLocalRing.maximalIdeal D.1.1:=by
  by_cases h0:x-Polynomial.aeval (R:=L) (Xk L K') p=0
  · have hsub0:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)=0:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=0;rw[haeval_val];exact h0)
    rw[hsub0];exact(IsLocalRing.maximalIdeal D.1.1).zero_mem
  · have hord_pos:0<S.ordVal D.1 (x-Polynomial.aeval (R:=L) (Xk L K') p):=by
     rw[horizPrimeDivEquivPlace_ord S hnoX D]
     have hfx0:toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p)≠0:=
      (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
     have hlt':Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
       (toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p))<1:=by
      rw[map_sub,toFX_aeval_Xk];exact hlt
     rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K') _ hfx0,
      ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt'
     omega
    have hmem_m:=((dvrOrd_pos_iff D.1.1 h0).mp hord_pos).2
    have hEq_sub:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1) =
      ⟨x-Polynomial.aeval (R:=L) (Xk L K') p,hdiff_in_D⟩:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=_;rw[haeval_val])
    rwa[hEq_sub]
 rw[←sub_eq_zero]
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 rw[hres_aeval p, ←map_sub]
 exact(IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max
lemma residue_aeval_ne_zero_of_ne_zero{K':Type*} [Field K'][Algebra L K']
  [Algebra (K0Field L) K'][IsScalarTower L (K0Field L) K']
  [FiniteDimensional (K0Field L) K'][Algebra.IsSeparable (K0Field L) K']
  (S:SmoothProjSurface L K')
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D })
  (p:Polynomial L)(hp:p≠0)(hXD:Xk L K'∈D.1.1):
  Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p≠0:=by
 let r:RatFunc L:=algebraMap L[X] (RatFunc L) p
 have hr0:r≠0:=(map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
 have hmem_r:baseHomX L K' r∈D.1.1:=D.2 r
 have hmem_rinv:baseHomX L K' r⁻¹∈D.1.1:=D.2 r⁻¹
 have hprod:(⟨baseHomX L K' r,hmem_r⟩:D.1.1)*⟨baseHomX L K' r⁻¹,hmem_rinv⟩=1:=by
  apply Subtype.ext
  change baseHomX L K' r*baseHomX L K' r⁻¹=1
  rw[←map_mul,mul_inv_cancel₀ hr0,map_one]
 have hres_ne:IsLocalRing.residue D.1.1 ⟨baseHomX L K' r,hmem_r⟩≠0:=fun h0=>by
  have h1:=congr_arg (IsLocalRing.residue D.1.1) hprod
  rw[map_mul,map_one,h0,zero_mul] at h1
  exact zero_ne_one h1
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 have haeval_eq:Polynomial.aeval (R:=L) aX p=⟨baseHomX L K' r,hmem_r⟩:=by
  apply Subtype.ext
  change D.1.1.val (Polynomial.aeval (R:=L) aX p)=baseHomX L K' (algebraMap L[X] (RatFunc L) p)
  rw[←Polynomial.aeval_algHom_apply D.1.1.val aX p,baseHomX_poly]
  rfl
 rw[hres_aeval p,haeval_eq]
 exact hres_ne
def mobile4CapFinset{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):Finset (CurveK4 C hC):=
 (((Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
  fun m=>CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1:BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_mobile4CapFinset{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){x:CurveK4 C hC}(hx:x∈mobile4CapFinset hC):
  ∃e∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   x=CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1:BaseField)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he,hEq.symm⟩
lemma mobile4Cap_spans_FX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   (((mobile4CapFinset hC).image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←support4Cap3_spans_curveK hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1:BaseField))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_,rfl⟩,hm0⟩
   refine(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr ?_
   simpa[Support4Cap,nag8,embed3] using hm
lemma mobile4Cap_missing_lifts_bound(keep:Keep)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}(hC:IsolatedCurve22J_7014 T k L0 C)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=by
 dsimp only
 let S_fin:=mobile4CapFinset hC
 have hS_rr_FX:((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
   Set (FiberX L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):
    Set (FiberX L (CurveK4 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_mobile4CapFinset hC hx
  exact monomial_mem_rrSpace_poleDivOfSet hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L,FiberX.finrank_eq]
  exact CurveK4.tame_K0 C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,hb_span,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hb_span,mobile4Cap_spans_FX hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
   FiberX L (CurveK4 C hC):=
  fun i=>(e_b i:FiberX L (CurveK4 C hC))
 have hs_exp:∀i, ∃e∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   s i=evalFX hC (MvPolynomial.monomial e (1:BaseField)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (CurveK4 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_mobile4CapFinset hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤poleDiv4Cap hC (Sum.inl (v_of γ)):=poleDivOfSet_nonneg hC _ _
   by_cases hΔ0:poleDiv4Cap hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨baseFieldEquivRatFunc
        (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.monomial e (1:BaseField))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzMobile -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
abbrev ShortFrame(L0:Cap4) (Q:Finset Poly4):Prop:=
 Submodule.span BaseField (Q:Set Poly4) =
  Submodule.span BaseField ((fun m=>MvPolynomial.monomial m (1:BaseField)) ''
   Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma ShortFrame.one{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q):
  (1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=by
 rw[h]
 refine Submodule.subset_span ⟨0, ?_, ?_⟩
 · simp[Koala7014.ShiftedBasis.Support4Cap]
 · exact(congr_fun (MvPolynomial.monomial_zero' (R:=BaseField) (σ:=Fin 4)) 1).trans
    (map_one MvPolynomial.C)
lemma ShortFrame.exists_nonzero{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q)
  (x:Fin 4→BaseField):
  ∃P∈Q,MvPolynomial.aeval x P≠0:=by
 by_contra! h0
 have hh:MvPolynomial.aeval x (1:Poly4)=0:=by
  refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval x p=0)
   (fun p hp=>h0 p hp) (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c p _ hp=>by rw[map_smul,hp,smul_zero]) h.one
 exact one_ne_zero ((map_one _).symm.trans hh)
lemma ShortFrame.selected{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q)
  (htd:L0.2.1≤L0.1){keep:Keep}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ)(γ:K)
  (P:Poly4)(hP:P∈Q):
  MvPolynomial.aeval (selectedJet keep M F γ) P=MvPolynomial.aeval (jetPoint M F γ) P:=by
 have hm:P∈Submodule.span BaseField (Q:Set Poly4):=Submodule.subset_span hP
 rw[h,←shiftedGen_span_eq_support4Cap_span (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd] at hm
 refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval (selectedJet keep M F γ) p =
  MvPolynomial.aeval (jetPoint M F γ) p) ?_ (by simp)
  (fun _ _ _ _ hx hy=>by rw[map_add,map_add,hx,hy])
  (fun c p _ hp=>by rw[map_smul,map_smul,hp]) hm
 intro p hp
 obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp hp
 obtain⟨_,hjl,_,hl⟩:=mem_shiftedIndex.mp hidx
 exact eval_shift_selected keep M F γ _ _ _ _ _
  ⟨hk.1.imp_right (fun h=>by omega),hk.2.imp_right (fun h=>by omega)⟩
lemma ShortFrame.sup_val{L0:Cap4}{Q:Finset Poly4}
  {E Γ₀:Type*} [Field E][Algebra BaseField E][LinearOrderedCommGroupWithZero Γ₀]
  (v:Valuation E Γ₀)(hv_const:∀c:BaseField,c≠0→v (algebraMap BaseField E c)=1)
  (φ:Poly4 →ₐ[BaseField] E)(h:ShortFrame L0 Q):
  Q.sup (fun p=>v (φ p)) =
   ((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
    (fun m=>MvPolynomial.monomial m (1:BaseField))).sup (fun p=>v (φ p)):=by
 apply Koala7014.ShiftedBasis.sup_val_eq_of_span_eq v hv_const φ
 rw[h,Finset.coe_image,Set.Finite.coe_toFinset]
theorem short_frame{h:ℕ}
  {nodeL wordL:Fin (2^18)→ L}(hnode:Function.Injective nodeL)
  {L0:Cap4}(htd:L0.2.1≤L0.1){keep:Keep}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ){Γ_C:Finset K}(hs:Γ_C⊆Γ)
  (hd:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤131071+h)
  (he:∀(γ:K)(hγ:γ∈Γ_C),
   let S:Finset (Fin (2^18)):=(F.mark γ (hs hγ)).bad.support
   178363≤S.card∧ ∀i∈S,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i):
  ∃Q:Finset Poly4,ShortFrame L0 Q ∧
   ∀γ∈Γ_C, ∃g:L[X], ∀p∈Q, ∃q:L[X],
    q.natDegree≤lamMode1 178363 (131071+h) L0 ∧
    MvPolynomial.aeval (selectedJet keep M F γ) p=algebraMap L[X] BaseField (g*q):=by
 let A (γ:K):Finset (Fin 262144):=
  if hγ:γ∈Γ_C then (F.mark γ (hs hγ)).bad.support else ∅
 have ha (γ:K) (hγ:γ∈Γ_C):178363≤(A γ).card:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).1
 have hv:Set.InjOn (fun γ=>liftPoly (F.scalar γ)) Γ_C:=by
  intro x hx y hy e
  exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
   (algebraMap K L).injective e)
 have he' (γ:K) (hγ:γ∈Γ_C):
   ∀i∈A γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).2
 obtain⟨Q,hQ,huse⟩:=Koala7014.ShiftedBasis.Compression.balanced
  (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
 refine⟨Q,hQ,fun γ hγ=> ?_⟩
 obtain⟨g,hg⟩:=huse γ hγ
  (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨q,hq,hq'⟩:=hg p hp
 refine⟨q,hq',?_⟩
 rw[ShortFrame.selected (L0:=L0) hQ htd hk M F γ p hp]
 exact hq
def shiftedMobileFinset{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(Q:Finset Poly4):Finset (CurveK4 C hC):=
 ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma shiftedMobileFinset_ne_zero{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(Q:Finset Poly4){x:CurveK4 C hC}
  (hx:x∈shiftedMobileFinset hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma shiftedMobileFinset_nonempty{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  (shiftedMobileFinset hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,CurveK4.fromPoly4 C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:CurveK4.fromPoly4 C hC p∈shiftedMobileFinset hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=
  ShortFrame.one hdet
 have h1_zero:CurveK4.fromPoly4 C hC (1:Poly4)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>CurveK4.fromPoly4 C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma mobileDivCurve_shifted_eq_poleDiv4Cap{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  let S_fin:=shiftedMobileFinset hC Q
  let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=
   (shiftedMobileFinset_nonempty hC hdet).image _
  mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
   (S_fin.image (toFX L (CurveK4 C hC))) hne=poleDiv4Cap hC:=by
 dsimp only
 let S_fin:=shiftedMobileFinset hC Q
 have hneS:S_fin.Nonempty:=shiftedMobileFinset_nonempty hC hdet
 let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=hneS.image _
 let:Algebra BaseField (FiberX L (CurveK4 C hC)):=
  ((algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
 let φ:Poly4 →ₐ[BaseField] FiberX L (CurveK4 C hC):=
  { toRingHom:=evalFX hC
    commutes':=fun r=>evalFX_C hC r }
 ext v
 have hv_const:∀c:BaseField,c≠0 →
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (algebraMap BaseField (FiberX L (CurveK4 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
   (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c))=1
  exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v
   ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
 have hsup_eq:=ShortFrame.sup_val
  (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ hdet
 let dL:ℤ:=mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
  (S_fin.image (toFX L (CurveK4 C hC))) hne v
 let dR:ℤ:=poleDiv4Cap hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:CurveK4.fromPoly4 C hC p=0
    · have hev0:evalFX hC p=0:=by
       change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:evalFX hC p∈S_fin.image (toFX L (CurveK4 C hC)):=
       Finset.mem_image.mpr ⟨CurveK4.fromPoly4 C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:evalFX hC p≠0:=
       (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hp0
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=shiftedMobileFinset_ne_zero hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:evalFX hC p≠0:=
     (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p):=hy_eq
    rw[hdL_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC q)) hp_poly
 have hRHS:((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:BaseField))).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_sh:=(Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
    have hm_bz:m∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
     ⟨hm_sh.2.2.2.2,hm_sh.2.2.1,hm_sh.2.1,hm_sh.2.2.2.1,hm_sh.1⟩
    exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField) ∈
        (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:BaseField)):=
       Finset.mem_image.mpr ⟨0,
        (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr
         (by simp[Koala7014.ShiftedBasis.Support4Cap]),rfl⟩
      have h1:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField)))=1:=by
       have:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) h0_mem
    · have hnn:0≤dR:=poleDivOfSet_nonneg hC _ v
      have hpos:0<(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[poleDiv4Cap,poleDivOfSet_apply] at hd0 hnn;omega
      have hneM:(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.Nonempty:=
       ⟨0,(Support4Cap_finite _ _ _ _ _).mem_toFinset.mpr (zero_mem_Support4Cap _ _ _ _ _)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
        (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:evalFX hC (MvPolynomial.monomial m (1:BaseField))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[poleDiv4Cap,poleDivOfSet_apply, ←hm_eq];omega
      have hm_bz:=(Support4Cap_finite _ _ _ _ _).mem_toFinset.mp hm_fin
      have hm_sh:m∈Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
       ⟨hm_bz.2.2.2.2,hm_bz.2.2.1,hm_bz.2.1,hm_bz.2.2.2.1,hm_bz.1⟩
      have hmem_img:MvPolynomial.monomial m (1:BaseField) ∈
        (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:BaseField)):=
       Finset.mem_image.mpr ⟨m,
        (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma shiftedMobile_spans_FX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  Submodule.span (RatFunc (RatFunc L))
   (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←support4Cap3_spans_curveK hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:embed3 m∈Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have h1:=hm.1;have h2:=hm.2.1;have h3:=hm.2.2.1;have h4:=hm.2.2.2
  refine⟨?_, ?_, ?_, ?_, ?_⟩<;>simp[embed3]
  · exact h4
  · exact h2
  · exact h1
  · exact h3
 have hmem_span:MvPolynomial.monomial (embed3 m) (1:BaseField) ∈
   Submodule.span BaseField (Q:Set Poly4):=by
  rw[hdet]
  exact Submodule.subset_span ⟨embed3 m,hm_sh,rfl⟩
 change evalFX hC (MvPolynomial.monomial (embed3 m) (1:BaseField))∈_
 refine Submodule.span_induction
  (p:=fun q _=>evalFX hC q∈Submodule.span (RatFunc (RatFunc L))
   (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,evalFX_C]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (baseFieldEquivRatFunc c)
   have hsm:algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c) *
     evalFX hC q=cRF•evalFX hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:CurveK4.fromPoly4 C hC q=0
 · change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨CurveK4.fromPoly4 C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma shiftedMobile_spans_FZ{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
 let eXZ:FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC):=RingEquiv.refl (CurveK4 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))):=by
  rw[shiftedMobile_spans_FX hC hdet];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:CurveK4 C hC:=(toFX L (CurveK4 C hC)).symm z
    let r0:K0Field L:=(K0Field.equivRatFunc L).symm r
    have hr':(K0Field.equivRatFunc L).symm r'=swapK0 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (K0Field L) (CurveK4 C hC) r0*zK =
     algebraMap (K0Field L) (CurveK4 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r'))*zK
    rw[hr',na2n]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma shiftedMobile_Z_bound{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C){Q:Finset Poly4}
  (hdet:ShortFrame L0 Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
  let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=
   (shiftedMobileFinset_nonempty hC hdet).image _
  let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
   (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=shiftedMobileFinset hC Q
 have hneS:(shiftedMobileFinset hC Q).Nonempty:=shiftedMobileFinset_nonempty hC hdet
 let S_Z:Finset (FiberZ L (CurveK4 C hC)):=S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=shiftedMobileFinset_ne_zero hC Q hm₀
 let y₀:FiberZ L (CurveK4 C hC):=toFX L (SwapK L (CurveK4 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (shiftedMobileFinset_ne_zero hC Q hm)
 let S_div:Finset (FiberZ L (CurveK4 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:FiberZ L (CurveK4 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,mobileDivCurve_apply,principalDiv_apply _ _ hy₀_ne v,
   poleDivMobileCurve_apply]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y +
     Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (FiberZ L (CurveK4 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))) hΔ_shift
  rw[Divisor.deg_add,deg_principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[poleDivMobileCurve_apply]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK4 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (FiberZ L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z':Set (FiberZ L (CurveK4 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK4 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[poleDivMobileCurve_apply]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (FiberZ L (CurveK4 C hC))):=by
   rw[shiftedMobile_spans_FZ hC hdet];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (FiberZ L (CurveK4 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (FiberZ L (CurveK4 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L]
  change ringChar L=0∨Module.finrank (K0Field L) (SwapK L (CurveK4 C hC))<ringChar L
  rw[(SwapK.finrank_eq L (CurveK4 C hC)).2]
  exact CurveK4.tame_K0 C hC
 have hG_le:=ConstFiber.different_deg_le_two_mul_deg_of_span_tame
  (RatFunc L) (FiberZ L (CurveK4 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end
end Quartz71.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCurve -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace Quartz71.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
lemma positive_different(keep:Keep)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5433)
  {L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 178363 (131071+M.overhead.toNat) L0 C)
  (hkeep:Admissible keep L0)
  (hG_pos:0<Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (selectedJet keep M F γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1):
  let k_deg:ℕ:=131071+M.overhead.toNat
  let ε:ℚ:=1-(1000*(lamMode1 178363 k_deg L0:ℚ))/(129*(p7000:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178363 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  one_le_deg_poleDiv4Cap hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 let nodeL:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[liftPoly,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.mark γ (hΓ_sub hγ)).bad.support
   178363≤S_γ.card∧ ∀i∈S_γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  intro γ hγ
  refine⟨(F.mark γ (hΓ_sub hγ)).bad.agreement,fun i hi=> ?_⟩
  dsimp only[liftPoly,nodeL,wordL]
  rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
 · obtain⟨Q,hdet,hB_factor⟩:=short_frame (h:=M.overhead.toNat)
    hnode_inj hC.chamber.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
   let S_fin:=shiftedMobileFinset hC Q
   have hne_S:S_fin.Nonempty:=shiftedMobileFinset_nonempty hC hdet
   have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>shiftedMobileFinset_ne_zero hC Q hm
   have hmiss_bound:=mobile4Cap_missing_lifts_bound keep M F hC Γ_C v_of hv_under hv_le hv_lt
   obtain⟨hb0_nn,hG_le⟩:=shiftedMobile_Z_bound hC hdet
   let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=S_fin
   let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=hne_S.image _
   let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
    (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
   let b_0:ℕ:=(Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
   have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=
    Int.toNat_of_nonneg hb0_nn
   let Γ_rat:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1
   let Γ_miss:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
   have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
    Finset.card_filter_add_card_filter_not _
   obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
    exists_minimal_tame_jung_resolution (C:=L) (K:=CurveK4 C hC) (CurveK4.tame_K0 C hC)
   have hAB_pos:0< inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S):=by
    rw[hAB_eq,CurveK4.finrank_K0_eq C hC];have:=hC.deg_pos;omega
   have hG_S_pos:0< inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S):=by
    rw[hRB_eq];exact hG_pos
   have hDA_le:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S)≤(a:ℤ):=by
    rw[mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
     mobileDivCurve_shifted_eq_poleDiv4Cap hC hdet,ha_cast]
   have hDB_eq:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S)=(b_0:ℤ):=by
    rw[mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S];exact hb0_cast.symm
   have hG_S_le:inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S)≤2*(b_0:ℤ):=by
    rw[hRB_eq,hb0_cast];exact hG_le
   have hmiss_S:2*(Γ_miss.card:ℤ) +
     inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S)≤2*(a:ℤ):=by
    rw[hRA_eq,ha_cast];exact hmiss_bound
   let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
   have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
    have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
   let C_pair:K→{ D:S.toProjModel.PrimeDiv // IsHorizX S D }:=fun γ=>
    (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
   let C_i:K→ S.toProjModel.PrimeDiv:=fun γ=>(C_pair γ).1
   have hG_lift:∀γ∈Γ_rat,IsRatLiftGraph S (z_of γ) (C_i γ):=fun γ hγ=>by
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    have hdeg1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1:=
     (Finset.mem_filter.mp hγ).2
    constructor
    · rw[horizPrimeDivEquivPlace_ord S hnoX (C_pair γ),Equiv.apply_symm_apply]
      have hfx_eq:
        toFX L (CurveK4 C hC) (zk L (CurveK4 C hC)-algebraMap L (CurveK4 C hC) (z_of γ)) =
        evalFX hC (MvPolynomial.X (3:Fin 4)) -
         algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)):=by
       rw[map_sub,evalFX_X3 hC];rfl
      rw[hfx_eq]
      have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
      have h3:baseFieldEquivRatFunc
        (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
        RatFunc.C (z_of γ):=by
       rw[MvPolynomial.aeval_X]
       change baseFieldEquivRatFunc
        (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
       rw[baseFieldEquivRatFunc_algebraMap];rfl
      rw[h3] at hlt
      have hne:evalFX hC (MvPolynomial.X (3:Fin 4)) -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))≠0:=by
       rw[evalFX_X3 hC]
       have hrew:
         algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X:RatFunc (RatFunc L)) -
         algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
         algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
        rw[map_sub];congr 1
       rw[hrew]
       refine(map_ne_zero_iff _
        (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
         (FiberX L (CurveK4 C hC))))).mpr ?_
       rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
       exact(map_ne_zero_iff _
        (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
        (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
      change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
       ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
      omega
    · rw[inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
       Equiv.apply_symm_apply,hdeg1];rfl
   have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
     (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
     (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (CurveK4 C hC)∈(C_i γ).1),
      q.natDegree≤lamMode1 178363 k_deg L0 ∧
      IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
       Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC),hXC⟩)
        (g*q)):=by
    intro γ hγ
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    obtain⟨g,factors⟩:=hB_factor γ hγC
    refine⟨g, ?_, ?_⟩
    · obtain⟨P_idx,hidx,hp'⟩:=ShortFrame.exists_nonzero hdet (selectedJet keep M F γ)
      obtain⟨q,_,hev_eq⟩:=factors P_idx hidx
      let p:=g*q
      have hp_ne:p≠0:=by
       intro h0
       apply hp'
       exact hev_eq.trans ((congrArg (algebraMap L[X] BaseField) h0).trans (map_zero _))
      let m₀:CurveK4 C hC:=CurveK4.fromPoly4 C hC P_idx
      have hm₀_ne:m₀≠0:=by
       intro h0
       have hmemC:P_idx∈C:=by
        rw[←CurveK4.ker_fromPoly4 C hC,RingHom.mem_ker];exact h0
       have hev0:MvPolynomial.aeval (selectedJet keep M F γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
       rw[hev_eq] at hev0
       exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
      have hm₀_S:m₀∈S_fin:=
       Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
      have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
        (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀)≤1:=by
       rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
      have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
        (horizPrimeDivEquivPlace S hnoX (C_pair γ))
        (toFX L (CurveK4 C hC) m₀ -
         algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
       rw[Equiv.apply_symm_apply]
       have h:=hv_lt γ hγC P_idx
       rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
       exact h
      obtain⟨hm₀C,hXC,hres⟩:=residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
      refine⟨m₀,hm₀_S,hm₀C, ?_⟩
      rw[hres]
      exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
    ·
     intro m hm
     obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
     obtain⟨q,hq_deg,hev_eq⟩:=factors P_idx hP_poly
     have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
       (horizPrimeDivEquivPlace S hnoX (C_pair γ))
       (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx))≤1:=by
      rw[Equiv.apply_symm_apply]
      exact hv_le γ hγC P_idx
     have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
       (horizPrimeDivEquivPlace S hnoX (C_pair γ))
       (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx) -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
         (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
      rw[Equiv.apply_symm_apply]
      have h:=hv_lt γ hγC P_idx
      rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
      exact h
     obtain⟨hmC,hXC,hres⟩:=
      residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
     exact⟨q,hmC,hXC,hq_deg,hres⟩
   have hp_pos:0<ringChar L:=by rw[ringChar_L];decide
   have heps_char:1000*lamMode1 178363 k_deg L0<129*ringChar L:=by
    rw[ringChar_L];exact hC.eps_pos
   have hcore:=core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178363 k_deg L0)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
   rw[hcard_split,ringChar_L] at hcore
   rw[←ha_cast]
   dsimp only[k_deg,ε] at hcore ⊢
   simpa using hcore
theorem selected_jet(keep:Keep):
 ∀(M:Model) {Γ:Finset K}
  (F:Family M Γ),
  0≤M.overhead→M.overhead≤5433 →
  ∀(L0:Cap4) (C:Ideal Poly4),
   (Admissible keep L0) →
   IsolatedCurve22J_7014 178363 (131071+M.overhead.toNat) L0 C →
   ∀(Γ_C:Finset K),
    Γ_C⊆Γ →
    (∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (selectedJet keep M F γ) f=0) →
    ((10000*Γ_C.card:ℕ):ℚ) ≤
     (Kcost1 178363 (131071+M.overhead.toNat) L0:ℚ)*deg4Cap C L0:=by
 intro M Γ F hoh_lo hoh_hi L0 C hkeep hC Γ_C hΓ_sub hΓ_vanish
 by_cases hΓ_empty:Γ_C= ∅
 · rw[hΓ_empty,Finset.card_empty,mul_zero,Nat.cast_zero]
   have hdeg_nn:(0:ℚ)≤deg4Cap C L0:=by
    rw[deg4Cap_eq_poleDiv4Cap_deg hC]
    have:=one_le_deg_poleDiv4Cap hC
    exact_mod_cast (show(0:ℤ)≤_ by omega)
   exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
     (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1):=
  fun γ hγ=>exists_finPlace_of_jetPoint hC (selectedJet keep M F γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) rfl
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:Poly4,
   (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178363 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
  have:=one_le_deg_poleDiv4Cap hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:baseFieldEquivRatFunc
       (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[baseFieldEquivRatFunc_algebraMap];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:baseFieldEquivRatFunc
       (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R:=BaseField) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))=_
      exact baseFieldEquivRatFunc_algebraMap _
     rw[h0] at h;exact h
    have h89:=card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact positive_different keep M F hoh_lo hoh_hi hC hkeep
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
 rw[deg4Cap_eq_poleDiv4Cap_deg hC]
 have hK:=scaled_max_le_Kcost1 178363 k_deg L0 hC.eps_pos
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(Kcost1 178363 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
end Quartz71.Curve
/- QuartzBridge -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 deg4Cap)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def point4(keep:Keep)(g:Decoders)(z:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (g z)
 ![ι sL,if keep.first then ι sL.derivative else 0,
  if keep.second then ι (Polynomial.hasseDeriv 2 sL) else 0,
  ι (Polynomial.C (algebraMap K L z))]
theorem fromInput_jet(h:Input r g t B V F a w)(keep:Keep)(z:K):
  selectedJet keep _ (fromInput h) z=point4 keep g z:=by
 simp only[selectedJet,fromInput,model,Model.label,sub_zero]
 rfl
theorem label_inj(keep:Keep)(g:Decoders):
  Function.Injective (fun z=>point4 keep g z 3):=by
 intro x y h
 apply(algebraMap K L).injective
 apply Polynomial.C_injective
 exact IsFractionRing.injective (Polynomial L) BaseField h
theorem decoder_inj(h:Input r g t B V F a w)(keep:Keep):
  Set.InjOn (fun z=>point4 keep g z 0) t:=by
 intro x hx y hy hxy
 apply h.inj hx hy
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact IsFractionRing.injective (Polynomial L) BaseField hxy
theorem retune{T k T' k':ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)
  (heps:1000*lamMode1 T' k' L0<129*p7000):
  IsolatedCurve22J_7014 T' k' L0 C:=
 ⟨hC.isPrime,hC.chamber,hC.cap_pos,heps,hC.dom_z,hC.dom_Y,hC.fin_over_z,
  hC.deg_pos,hC.deg_lt_p,hC.isolated⟩
theorem eps_old{k:ℕ}{L0:Cap4}(heps:1000*lamMode1 178363 k L0<129*p7000):
  1000*lamMode1 179108 k L0<129*p7000:=by
 exact heps
theorem lam_mono{T k k':ℕ}{L0:Cap4}(hk:k≤k'):
  lamMode1 T k L0≤lamMode1 T k' L0:=by
 unfold lamMode1
 exact Nat.add_le_add (Nat.add_le_add_right
  (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hk _)) _) (Nat.mul_le_mul_right _ hk)
theorem cost_low{T k:ℕ}{L0:Cap4}(hlam:lamMode1 T k L0≤18720360):
  1000*lamMode1 T k L0<129*p7000∧Kcost1 T k L0≤89000:=by
 constructor
 · change _<274861129857
   omega
 unfold Kcost1
 dsimp only
 apply max_le le_rfl
 set a:=129*p7000-1000*lamMode1 T k L0
 have ha:256140769857≤a:=by
  change 256140769857≤274861129857-_
  omega
 have ha0:0<a:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
 change 40000*274861129857*(274861129857+a)+a*a-1≤_
 have h2:40000*274861129857*(274861129857+a)≤89000*(a*a):=by
  nlinarith only[ha,sq_nonneg (a-256140769857),Nat.sub_add_cancel ha]
 omega
theorem value_cost{d k:ℕ}(hd:d≤700)(hk:k≤136504):
  1000*lamMode1 178363 k (d,0,0,0)<129*p7000 ∧
  Kcost1 178363 k (d,0,0,0)≤89000:=by
 apply cost_low
 apply(lam_mono hk).trans
 change 15146*(d-0)+235368+136504*0≤18720360
 omega
end Curve
open Curve
theorem Input.isolated(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (keep:Keep){L0:Cap4}{C:Ideal Poly4}(hk:Admissible keep L0)
  (hC:IsolatedCurve22J_7014 178363 (131071+(B.natDegree-a)) L0 C)
  (hv:∀z∈Γ, ∀f∈C,eval (point4 keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (Kcost1 178363 (131071+(B.natDegree-a)) L0:ℚ)*deg4Cap C L0:=by
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).overhead:=by simp[model]
 have ht:(model r (B.natDegree-a)).overhead≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 have hc:=selected_jet keep _ (fromInput h) hs ht L0 C hk
 rw[hm] at hc
 refine hc hC Γ hΓ ?_
 intro z hz f hf
 rw[fromInput_jet]
 exact hv z hz f hf
end Quartz71
end
namespace Quartz71.Census
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
/- QuartzCensus -/
section
structure Core(C:Ideal Poly4):Prop where
 isPrime:C.IsPrime
 dom_z:∀f:Polynomial BaseField,f≠0 →
  Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f∉C
 dom_Y:∀f:Polynomial BaseField,f≠0 →
  Polynomial.aeval (MvPolynomial.X (0:Fin 4)) f∉C
 fin_over_z:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
 deg_pos:1≤Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
 deg_lt_p:Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)<p7000
def Spans(C:Ideal Poly4)(S:Set (Fin 3 →₀ ℕ)):Prop:=
 Submodule.span RatZ ((fun m=>Ideal.Quotient.mk (C.map toPoly3Z)
  (MvPolynomial.monomial m (1:RatZ))) '' S)= ⊤
def Rectangle(d a:ℕ):Set (Fin 3 →₀ ℕ):=
 {m | m 0≤d∧m 1≤a∧m 2=0}
def Slice(s:Cap4):Set (Fin 3 →₀ ℕ):=
 nag8 s.1 s.2.1 s.2.2.1 s.2.2.2
abbrev Witness(C:Ideal Poly4) (D:ℕ):=
 IsolatedCurve22J_7014 0 0 (D,D,D,2*D) C
def rectPoint(g:Decoders)(z:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 ![ι (liftPoly (g z)),ι (Polynomial.C (algebraMap K L (σ z))),0,
  ι (Polynomial.C (algebraMap K L z))]
def PoleBound(C:Ideal Poly4)(i:Fin 4)(n:ℕ):Prop:=
 ∀D (hC:Witness C D),Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
  (poleDivOfSet hC ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ)))≤(n:ℤ)
end
/- QuartzWitness -/
section
open Bezoutian3Cap7000 (poly4SubmonoidZ isLocalization_poly3Z)
variable{C:Ideal Poly4}{P J:Ideal Poly3Z}
lemma Core.prime(h:Core C):(C.map toPoly3Z).IsPrime:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 have hdisj:Disjoint (poly4SubmonoidZ:Set Poly4) (C:Set Poly4):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hm
  exact h.dom_z f hf hm
 exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C h.isPrime hdisj
lemma integral_coordinates{R:Type} [Field R]{P:Ideal (MvPolynomial (Fin 3) R)}(h:P.IsPrime)
  (hi:∀i:Fin 3,IsIntegral R (Ideal.Quotient.mk P (MvPolynomial.X i))):
  P.IsMaximal:=by
 let _:P.IsPrime:=h
 let _:IsDomain (MvPolynomial (Fin 3) R ⧸ P):=Ideal.Quotient.isDomain _
 have ha:Algebra.IsIntegral R (MvPolynomial (Fin 3) R ⧸ P):=by
  constructor
  intro x
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a=>
   change IsIntegral R (algebraMap R (MvPolynomial (Fin 3) R ⧸ P) a)
   exact isIntegral_algebraMap
  | add f g hf hg=>rw[map_add];exact hf.add hg
  | mul_X f i hf=>rw[map_mul];exact hf.mul (hi i)
 have hinj:Function.Injective (algebraMap R (MvPolynomial (Fin 3) R ⧸ P)):=RingHom.injective _
 have hf:IsField (MvPolynomial (Fin 3) R ⧸ P):=
  (Algebra.IsIntegral.isField_iff_isField (R:=R) (S:=MvPolynomial (Fin 3) R ⧸ P) hinj).mp
   (Field.toIsField R)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hf
lemma quotient_aeval(P:Ideal Poly3Z)(i:Fin 3)(f:Polynomial RatZ):
  Polynomial.aeval (MvPolynomial.X i) f∈P↔
   Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) f=0:=by
 rw[←Ideal.Quotient.eq_zero_iff_mem]
 exact Iff.of_eq (congrArg (fun x=>x=0)
  (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ RatZ P) (MvPolynomial.X i) f).symm)
lemma Core.relations(h:Core C):
  ∃R:Fin 3→ Poly3Z,(Ideal.span {R 0,R 1,R 2}).IsMinimalPrime (C.map toPoly3Z):=by
 let I:=C.map toPoly3Z
 have hi:I.IsPrime:=h.prime
 let _:Module.Finite RatZ (Poly3Z ⧸ I):=h.fin_over_z
 have ha:Algebra.IsIntegral RatZ (Poly3Z ⧸ I):=Algebra.IsIntegral.of_finite RatZ _
 have hc (i:Fin 3):∃f:Polynomial RatZ,f.Monic ∧
   Polynomial.aeval (MvPolynomial.X i) f∈I:=by
  obtain⟨f,hf,he⟩:=ha.isIntegral (Ideal.Quotient.mk I (MvPolynomial.X i))
  exact⟨f,hf,(quotient_aeval I i f).mpr he⟩
 choose f hf hmem using hc
 let R:Fin 3→ Poly3Z:=fun i=>Polynomial.aeval (MvPolynomial.X i) (f i)
 have hs:Ideal.span {R 0,R 1,R 2}≤I:=by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl)
  · exact hmem _
  · exact hmem _
  · exact hmem _
 refine⟨R,⟨hi,hs⟩,?_⟩
 intro J hJ hJI
 have hm:J.IsMaximal:=by
  refine integral_coordinates hJ.1 fun i=>⟨f i,hf i,(quotient_aeval J i _).mp ?_⟩
  apply hJ.2
  exact Ideal.subset_span (show R i∈({R 0,R 1,R 2}:Set Poly3Z) by fin_cases i<;>simp)
 exact(hm.eq_of_le hi.ne_top hJI).ge
lemma Core.witness(h:Core C):∃D,Witness C D:=by
 obtain⟨R,hr⟩:=h.relations
 let B:=Finset.univ.sup fun i=>(R i).support.sup fun d=>d 0+d 1+d 2
 let D:=3*B+1
 let cap:Cap4:=(B,B,B,2*B)
 refine⟨D,h.isPrime,?_,?_,?_,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p,
  fun _=>cap,R,?_,?_,?_,?_,?_,?_,hr⟩
 · simp only[Chamber4];omega
 · unfold D;omega
 · simp[lamMode1,p7000]
 · intro i;simp only[Chamber4,cap];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · intro i d hd
   have hb:d 0+d 1+d 2≤B:=
    le_trans (Finset.le_sup (f:=fun d:Fin 3 →₀ ℕ=>d 0+d 1+d 2) hd)
     (Finset.le_sup (f:=fun i=>(R i).support.sup fun d=>d 0+d 1+d 2) (Finset.mem_univ i))
   change d 2≤B∧d 1+d 2≤B∧d 1+2*d 2≤2*B∧d 0+d 1+d 2≤B
   omega
end
end
end Quartz71.Census
/- QuartzAtlas -/
namespace Quartz71.Census
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Bezoutian3Cap7000 (na1K ratZEquivRatFunc ratZEquivK0Field)
structure Window where
 support:Set (Fin 4 →₀ ℕ)
 finite:support.Finite
 zero:0∈support
 value:Finsupp.single 0 1∈support
namespace Window
variable(W:Window){C:Ideal Poly4}{D:ℕ}
instance:Finite W.support:=W.finite.to_subtype
def front:Set (Fin 3 →₀ ℕ):={m | embed3 m∈W.support}
def terms:Finset Poly4:=W.finite.toFinset.image
 (fun m=>MvPolynomial.monomial m (1:BaseField))
def generates(Q:Finset Poly4):Prop:=
 Submodule.span BaseField (Q:Set Poly4) =
  Submodule.span BaseField (W.terms:Set Poly4)
theorem term_mem{m:Fin 4 →₀ ℕ}(hm:m∈W.support):
  MvPolynomial.monomial m (1:BaseField)∈W.terms:=
 Finset.mem_image_of_mem _ (W.finite.mem_toFinset.mpr hm)
theorem one_mem{Q:Finset Poly4}(he:W.generates Q):
  (1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=by
 rw[he]
 exact Submodule.subset_span (by simpa using W.term_mem W.zero)
theorem spans_curve(hC:Witness C D)(hspan_ratZ:Spans C W.front):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
    (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
     W.front)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 unfold Spans at hspan_ratZ
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span RatZ
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))) ''
    W.front):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
      (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
       W.front))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change TameJung7000.toFX L (CurveK4 C hC)
     (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
    TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))))
   congr 1
   rw[CurveK4.fromPoly4_eq_mk_toPoly3Z,na1K];rfl)
  (by rw[map_zero,map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add,map_add];exact Submodule.add_mem _ ha hb)
  (fun r y _ hy=>by
   have hsmul:TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm (r•y)) =
     (ratZEquivRatFunc r) •
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y):=by
    rw[map_smul]
    change TameJung7000.toFX L (CurveK4 C hC)
      (algebraMap RatZ (CurveK4 C hC) r*(CurveK4.toQuotEquiv C hC).symm y) =
     algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (ratZEquivRatFunc r) *
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y)
    rw[map_mul]
    congr 1
    change algebraMap RatZ (CurveK4 C hC) r =
     algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
    rw[AlgEquiv.symm_apply_apply]
   rw[hsmul]
   exact Submodule.smul_mem _ _ hy) hx_mem
 simpa[xQ] using hmem
def pole(hC:Witness C D):Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 poleDivOfSet hC W.support
def weight(hC:Witness C D):ℤ:=
 Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)
end Window
end
end Quartz71.Census
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzEnvelope -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
variable(W:Window){C:Ideal Poly4}{D:ℕ}
def moving
  (hC:Witness C D)(Q:Finset Poly4):Finset (CurveK4 C hC):=
 ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma moving_ne_zero
  (hC:Witness C D)(Q:Finset Poly4){x:CurveK4 C hC}
  (hx:x∈moving hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma moving_nonempty
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  (moving hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,CurveK4.fromPoly4 C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:CurveK4.fromPoly4 C hC p∈moving hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:Poly4)∈Submodule.span BaseField (Q:Set Poly4):=
  W.one_mem hdet
 have h1_zero:CurveK4.fromPoly4 C hC (1:Poly4)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>CurveK4.fromPoly4 C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma moving_pole
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  let S_fin:=moving hC Q
  let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=
   (moving_nonempty W hC hdet).image _
  mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
   (S_fin.image (toFX L (CurveK4 C hC))) hne=W.pole hC:=by
 dsimp only
 let S_fin:=moving hC Q
 have hneS:S_fin.Nonempty:=moving_nonempty W hC hdet
 let hne:(S_fin.image (toFX L (CurveK4 C hC))).Nonempty:=hneS.image _
 let:Algebra BaseField (FiberX L (CurveK4 C hC)):=
  ((algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
 let φ:Poly4 →ₐ[BaseField] FiberX L (CurveK4 C hC):=
  { toRingHom:=evalFX hC
    commutes':=fun r=>evalFX_C hC r }
 ext v
 have hv_const:∀c:BaseField,c≠0 →
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (algebraMap BaseField (FiberX L (CurveK4 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
   (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c))=1
  exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v
   ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
 have hsup_eq:=Koala7014.ShiftedBasis.sup_val_eq_of_span_eq
  (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ
  (A:=Q) (B:=W.terms) hdet
 let dL:ℤ:=mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
  (S_fin.image (toFX L (CurveK4 C hC))) hne v
 let dR:ℤ:=W.pole hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:CurveK4.fromPoly4 C hC p=0
    · have hev0:evalFX hC p=0:=by
       change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:evalFX hC p∈S_fin.image (toFX L (CurveK4 C hC)):=
       Finset.mem_image.mpr ⟨CurveK4.fromPoly4 C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:evalFX hC p≠0:=
       (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hp0
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=moving_ne_zero hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:evalFX hC p≠0:=
     (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p):=hy_eq
    rw[hdL_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC q)) hp_poly
 have hRHS:((W.finite).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:BaseField))).sup
   (fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_bz:=W.finite.mem_toFinset.mp hm
    exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField) ∈
        (W.finite).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:BaseField)):=
       Finset.mem_image.mpr ⟨0,
         (W.finite.mem_toFinset.mpr W.zero),rfl⟩
      have h1:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField)))=1:=by
       have:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:BaseField))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) h0_mem
    · have hnn:0≤dR:=poleDivOfSet_nonneg hC _ v
      have hpos:0<(W.finite).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[Window.pole,poleDivOfSet_apply] at hd0 hnn;omega
      have hneM:(W.finite).toFinset.Nonempty:=
       ⟨0,(W.finite).mem_toFinset.mpr (W.zero)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (W.finite).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
        (W.finite).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
         (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:evalFX hC (MvPolynomial.monomial m (1:BaseField))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[Window.pole,poleDivOfSet_apply, ←hm_eq];omega
      have hm_bz:=(W.finite).mem_toFinset.mp hm_fin
      have hm_sh:m∈W.support:=hm_bz
      have hmem_img:MvPolynomial.monomial m (1:BaseField) ∈
        (W.finite).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:BaseField)):=
       Finset.mem_image.mpr ⟨m,
        (W.finite).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma moving_spans_FX(hs:Spans C W.front)
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  Submodule.span (RatFunc (RatFunc L))
   (((moving hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.spans_curve hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:embed3 m∈W.support:=hm
 have hmem_span:MvPolynomial.monomial (embed3 m) (1:BaseField) ∈
   Submodule.span BaseField (Q:Set Poly4):=by
  unfold Window.generates at hdet
  rw[hdet]
  exact Submodule.subset_span (W.term_mem hm_sh)
 change evalFX hC (MvPolynomial.monomial (embed3 m) (1:BaseField))∈_
 refine Submodule.span_induction
  (p:=fun q _=>evalFX hC q∈Submodule.span (RatFunc (RatFunc L))
   (((moving hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,evalFX_C]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (baseFieldEquivRatFunc c)
   have hsm:algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c) *
     evalFX hC q=cRF•evalFX hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:CurveK4.fromPoly4 C hC q=0
 · change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨CurveK4.fromPoly4 C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma moving_spans_FZ(hs:Spans C W.front)
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
 let eXZ:FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC):=RingEquiv.refl (CurveK4 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((moving hC Q).image (toFX L (CurveK4 C hC)):
    Finset (FiberX L (CurveK4 C hC))):Set (FiberX L (CurveK4 C hC))):=by
  rw[moving_spans_FX W hs hC hdet];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))):Finset (FiberZ L (CurveK4 C hC))):
    Set (FiberZ L (CurveK4 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:CurveK4 C hC:=(toFX L (CurveK4 C hC)).symm z
    let r0:K0Field L:=(K0Field.equivRatFunc L).symm r
    have hr':(K0Field.equivRatFunc L).symm r'=swapK0 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (K0Field L) (CurveK4 C hC) r0*zK =
     algebraMap (K0Field L) (CurveK4 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r'))*zK
    rw[hr',na2n]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma moving_Z_bound(hs:Spans C W.front)
  (hC:Witness C D){Q:Finset Poly4}
  (hdet:W.generates Q):
  let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
  let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=
   (moving_nonempty W hC hdet).image _
  let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
   (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=moving hC Q
 have hneS:(moving hC Q).Nonempty:=moving_nonempty W hC hdet
 let S_Z:Finset (FiberZ L (CurveK4 C hC)):=S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=moving_ne_zero hC Q hm₀
 let y₀:FiberZ L (CurveK4 C hC):=toFX L (SwapK L (CurveK4 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
   (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (moving_ne_zero hC Q hm)
 let S_div:Finset (FiberZ L (CurveK4 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:FiberZ L (CurveK4 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,mobileDivCurve_apply,principalDiv_apply _ _ hy₀_ne v,
   poleDivMobileCurve_apply]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y +
     Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (FiberZ L (CurveK4 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))) hΔ_shift
  rw[Divisor.deg_add,deg_principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[poleDivMobileCurve_apply]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK4 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (FiberZ L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z':Set (FiberZ L (CurveK4 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK4 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[poleDivMobileCurve_apply]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (FiberZ L (CurveK4 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (FiberZ L (CurveK4 C hC))):=by
   rw[moving_spans_FZ W hs hC hdet];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (FiberZ L (CurveK4 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (FiberZ L (CurveK4 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L]
  change ringChar L=0∨Module.finrank (K0Field L) (SwapK L (CurveK4 C hC))<ringChar L
  rw[(SwapK.finrank_eq L (CurveK4 C hC)).2]
  exact CurveK4.tame_K0 C hC
 have hG_le:=ConstFiber.different_deg_le_two_mul_deg_of_span_tame
  (RatFunc L) (FiberZ L (CurveK4 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end Quartz71.Census
end
/- QuartzStill -/
section
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Quartz71.Curve (Model Family double_count_lt_seven_mul_7014)
variable(W:Window){C:Ideal Poly4}{D:ℕ}
theorem Window.weight_pos(hC:Witness C D):
  1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hle:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,Window.pole,poleDivOfSet_apply]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have hY_pole_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
  by_contra hlt;push Not at hlt
  have hnn:0≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk:=fun v=>by
   rw[Finsupp.zero_apply,poleDivElem_apply hYk_ne v];omega
  have h0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk=0:=by
   ext v
   by_contra hne
   have hne':poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v≠0:=by simpa using hne
   have hpos:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v:=by
    have:=hnn v;rw[Finsupp.zero_apply] at this;omega
   have hdeg_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
     (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
    unfold Divisor.deg
    rw[Finsupp.sum]
    have hv_mem:v∈(poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk).support:=
     Finsupp.mem_support_iff.mpr hne'
    have hterm:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) v:ℤ):=
     one_le_mul_of_one_le_of_one_le hpos
      (by exact_mod_cast Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) v)
    have hsum_ge:=Finset.single_le_sum
     (f:=fun w=>poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk w *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) w:ℤ))
     (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
    linarith
   omega
  have hYk_rr0:Yk∈rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:=fun v=>by
   have hv0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v=0:=by rw[h0];rfl
   rw[poleDivElem_apply hYk_ne v] at hv0
   rw[Finsupp.zero_apply,
    Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hYk_ne 0]
   omega
  have hYk_alg:IsAlgebraic (RatFunc L) Yk:=by
   let A0:Subalgebra (RatFunc L) (FiberX L (CurveK4 C hC)):=
    { carrier:=
       (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:Set (FiberX L (CurveK4 C hC)))
      add_mem':=(rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0).add_mem
      one_mem':=fun v=>by simp
      mul_mem':=fun hf hg=>by
       simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) hf hg
      algebraMap_mem':=fun c v=>by
       change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c)≤WithZero.exp 0
       rw[WithZero.exp_zero]
       rcases eq_or_ne c 0 with rfl | hc
       · simp
       · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc] }
   letI:FiniteDimensional (RatFunc L) A0:=
    inferInstanceAs
     (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0))
   exact(IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk,hYk_rr0⟩:A0))).isAlgebraic
  obtain⟨f,hf0,hfev⟩:=hYk_alg
  let fB:Polynomial BaseField:=f.map baseFieldEquivRatFunc.symm.toRingHom
  have hfB0:fB≠0:=fun hzero=>
   hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective
    (by simpa[fB] using hzero))
  have hev_all:∀g:Polynomial (RatFunc L),
    evalFX hC (Polynomial.aeval (MvPolynomial.X (0:Fin 4))
      (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
     Polynomial.aeval (R:=RatFunc L) Yk g:=fun g=>by
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
     map_mul,map_pow,MvPolynomial.algebraMap_eq,evalFX_C]
    change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c))*Yk^n=_
    rw[AlgEquiv.apply_symm_apply]
  have hmemC:Polynomial.aeval (MvPolynomial.X (0:Fin 4)) fB∈C:=by
   rw[←ker_evalFX hC,RingHom.mem_ker,hev_all f,hfev]
  exact hC.dom_Y fB hfB0 hmemC
 exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hle)
theorem still
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5433)
  (hC:Witness C D)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (FiberX L (CurveK4 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hpoleY_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,Window.pole,poleDivOfSet_apply]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.deg_mono _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>liftPoly (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136504:=fun γ hγ=>by
  dsimp only[s_of,liftPoly]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 let nodeL:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178363≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.mark γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,liftPoly,nodeL,wordL]
   rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  exact le_trans B.agreement (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←evalFX_X3 hC];exact hv_z γ hγ
  rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end Quartz71.Census
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
/- QuartzMissing -/
section
variable(W:Window){C:Ideal Poly4}{D:ℕ}
def plainFamily
  (hC:Witness C D):Finset (CurveK4 C hC):=
 (((W.finite).toFinset).image
  fun m=>CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1:BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_plainFamily
  (hC:Witness C D){x:CurveK4 C hC}(hx:x∈plainFamily W hC):
  ∃e∈W.support,
   x=CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1:BaseField)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(W.finite).mem_toFinset.mp he,hEq.symm⟩
lemma plainSpans(hs:Spans C W.front)
  (hC:Witness C D):
  Submodule.span (RatFunc (RatFunc L))
   (((plainFamily W hC).image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.spans_curve hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1:BaseField))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_,rfl⟩,hm0⟩
   refine(W.finite).mem_toFinset.mpr ?_
   exact hm
lemma missing_bound(M:Curve.Model)(jet:K→Fin 4→BaseField)(hs:Spans C W.front)
   (hC:Witness C D)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=by
 dsimp only
 let S_fin:=plainFamily W hC
 have hS_rr_FX:((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
   Set (FiberX L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):
    Set (FiberX L (CurveK4 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_plainFamily W hC hx
  exact monomial_mem_rrSpace_poleDivOfSet hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L,FiberX.finrank_eq]
  exact CurveK4.tame_K0 C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,hb_span,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hb_span,plainSpans W hs hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
   FiberX L (CurveK4 C hC):=
  fun i=>(e_b i:FiberX L (CurveK4 C hC))
 have hs_exp:∀i, ∃e∈W.support,
   s i=evalFX hC (MvPolynomial.monomial e (1:BaseField)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (CurveK4 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_plainFamily W hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Curve.Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤W.pole hC (Sum.inl (v_of γ)):=poleDivOfSet_nonneg hC _ _
   by_cases hΔ0:W.pole hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨baseFieldEquivRatFunc
        (MvPolynomial.aeval (jet γ) (MvPolynomial.monomial e (1:BaseField))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzReady -/
section
open Quartz71.Curve (Model Family fieldHom_injective residue_eq_aeval_of_place_val_lt residue_aeval_ne_zero_of_ne_zero)
def Prepared(W:Window)(jet:K→Fin 4→BaseField)(Ω:Finset K)(n:ℕ):Prop:=
 ∃Q:Finset Poly4,W.generates Q ∧
  ∀γ∈Ω, ∃g:L[X], ∀P∈Q, ∃q:L[X],q.natDegree≤n ∧
   MvPolynomial.aeval (jet γ) P=algebraMap L[X] BaseField (g*q)
theorem Window.exists_term{W:Window}{Q:Finset Poly4}(hQ:W.generates Q)
  {x:Fin 4→BaseField}{n:ℕ}{g:L[X]}(hx:∀P∈Q, ∃q:L[X],
   q.natDegree≤n∧MvPolynomial.aeval x P=algebraMap L[X] BaseField (g*q)):
  ∃P∈Q, ∃r:L[X],r≠0 ∧
   MvPolynomial.aeval x P=algebraMap L[X] BaseField r:=by
 by_contra! hh
 have hzero:∀P∈Q,MvPolynomial.aeval x P=0:=by
  intro P hP
  obtain⟨q,_,he⟩:=hx P hP
  have hr:g*q=0:=Classical.byContradiction fun hn=>hh _ hP _ hn he
  rw[he,hr,map_zero]
 have hmem:(1:Poly4)∈LinearMap.ker (MvPolynomial.aeval x).toLinearMap:=by
  refine(Submodule.span_le.mpr ?_:Submodule.span BaseField (Q:Set Poly4) ≤
   LinearMap.ker (MvPolynomial.aeval x).toLinearMap) (W.one_mem hQ)
  exact fun P hP=>hzero _ hP
 change MvPolynomial.aeval x (1:Poly4)=0 at hmem
 rw[map_one] at hmem
 exact one_ne_zero hmem
variable(W:Window){C:Ideal Poly4}{D:ℕ}
lemma mobile_price(M:Model)(jet:K→Fin 4→BaseField)
  (h₃:∀γ,jet γ 3=algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:Cap4)(hC:Witness C D)(hs:Spans C W.front)
  (heps:1000*lamMode1 178363 (131071+M.overhead.toNat) L0<129*p7000)
  (hG_pos:0<Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
  (Γ_C:Finset K)
  (hprep:Prepared W jet Γ_C (lamMode1 178363 (131071+M.overhead.toNat) L0))
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1):
  let k_deg:ℕ:=131071+M.overhead.toNat
  let ε:ℚ:=1-(1000*(lamMode1 178363 k_deg L0:ℚ))/(129*(p7000:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178363 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 obtain⟨Q,hdet,hfactor⟩:=hprep
 let S_fin:=moving hC Q
 have hne_S:S_fin.Nonempty:=moving_nonempty W hC hdet
 have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>moving_ne_zero hC Q hm
 have hmiss_bound:=missing_bound W M jet hs hC Γ_C v_of hv_under hv_le hv_lt
 obtain⟨hb0_nn,hG_le⟩:=moving_Z_bound W hs hC hdet
 let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=S_fin
 let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=hne_S.image _
 let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
  (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
 let b_0:ℕ:=(Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
 have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=
  Int.toNat_of_nonneg hb0_nn
 let Γ_rat:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1
 let Γ_miss:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
 have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
  Finset.card_filter_add_card_filter_not _
 obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
  exists_minimal_tame_jung_resolution (C:=L) (K:=CurveK4 C hC) (CurveK4.tame_K0 C hC)
 have hAB_pos:0< inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S):=by
  rw[hAB_eq,CurveK4.finrank_K0_eq C hC];have:=hC.deg_pos;omega
 have hG_S_pos:0< inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S):=by
  rw[hRB_eq];exact hG_pos
 have hDA_le:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S)≤(a:ℤ):=by
  rw[mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
   moving_pole W hC hdet,ha_cast]
 have hDB_eq:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S)=(b_0:ℤ):=by
  rw[mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S];exact hb0_cast.symm
 have hG_S_le:inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S)≤2*(b_0:ℤ):=by
  rw[hRB_eq,hb0_cast];exact hG_le
 have hmiss_S:2*(Γ_miss.card:ℤ) +
   inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S)≤2*(a:ℤ):=by
  rw[hRA_eq,ha_cast];exact hmiss_bound
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let C_pair:K→{ D:S.toProjModel.PrimeDiv // IsHorizX S D }:=fun γ=>
  (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
 let C_i:K→ S.toProjModel.PrimeDiv:=fun γ=>(C_pair γ).1
 have hG_lift:∀γ∈Γ_rat,IsRatLiftGraph S (z_of γ) (C_i γ):=fun γ hγ=>by
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  have hdeg1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1:=
   (Finset.mem_filter.mp hγ).2
  constructor
  · rw[horizPrimeDivEquivPlace_ord S hnoX (C_pair γ),Equiv.apply_symm_apply]
    have hfx_eq:
      toFX L (CurveK4 C hC) (zk L (CurveK4 C hC)-algebraMap L (CurveK4 C hC) (z_of γ)) =
      evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)):=by
     rw[map_sub,evalFX_X3 hC];rfl
    rw[hfx_eq]
    have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
    have h3:baseFieldEquivRatFunc
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
      RatFunc.C (z_of γ):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change baseFieldEquivRatFunc
      (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
     rw[baseFieldEquivRatFunc_algebraMap];rfl
    rw[h3] at hlt
    have hne:evalFX hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))≠0:=by
     rw[evalFX_X3 hC]
     have hrew:
       algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
        (RatFunc.X:RatFunc (RatFunc L)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
       algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
        (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
      rw[map_sub];congr 1
     rw[hrew]
     refine(map_ne_zero_iff _
      (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
       (FiberX L (CurveK4 C hC))))).mpr ?_
     rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
     exact(map_ne_zero_iff _
      (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
    change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
    rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
     ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
    omega
  · rw[inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
     Equiv.apply_symm_apply,hdeg1];rfl
 have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (CurveK4 C hC)∈(C_i γ).1),
    q.natDegree≤lamMode1 178363 k_deg L0 ∧
    IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC),hXC⟩)
      (g*q)):=by
  intro γ hγ
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  obtain⟨g,hfact⟩:=hfactor γ hγC
  refine⟨g, ?_, ?_⟩
  · obtain⟨P_idx,hidx,p,hp_ne,hev_eq⟩:=Window.exists_term hdet hfact
    let m₀:CurveK4 C hC:=CurveK4.fromPoly4 C hC P_idx
    have hm₀_ne:m₀≠0:=by
     intro h0
     have hmemC:P_idx∈C:=by
      rw[←CurveK4.ker_fromPoly4 C hC,RingHom.mem_ker];exact h0
     have hev0:MvPolynomial.aeval (jet γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
     rw[hev_eq] at hev0
     exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
    have hm₀_S:m₀∈S_fin:=
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
    have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀)≤1:=by
     rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ))
      (toFX L (CurveK4 C hC) m₀ -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
     exact h
    obtain⟨hm₀C,hXC,hres⟩:=residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
    refine⟨m₀,hm₀_S,hm₀C, ?_⟩
    rw[hres]
    exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
  · intro m hm
    obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    obtain⟨q,hq_deg,hev_eq⟩:=hfact _ hP_poly
    have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ))
      (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx))≤1:=by
     rw[Equiv.apply_symm_apply]
     exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
      (horizPrimeDivEquivPlace S hnoX (C_pair γ))
      (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
     exact h
    obtain⟨hmC,hXC,hres⟩:=
     residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
    exact⟨q,hmC,hXC,hq_deg,hres⟩
 have hp_pos:0<ringChar L:=by rw[ringChar_L];decide
 have heps_char:1000*lamMode1 178363 k_deg L0<129*ringChar L:=by
  rw[ringChar_L];exact heps
 have hcore:=core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
  hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178363 k_deg L0)
  heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
 rw[hcard_split,ringChar_L] at hcore
 rw[←ha_cast]
 dsimp only[k_deg,ε] at hcore ⊢
 simpa using hcore
end
end
end Quartz71.Census
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPrice -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
section
open Quartz71.Curve (Model Family exists_finPlace_of_jetPoint)
open Koala7014.IsolatedJet22J (scaled_max_le_Kcost1)
variable(W:Window){C:Ideal Poly4}{D:ℕ}
theorem window_price(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5433)
  (jet:K→Fin 4→BaseField)(h₀:∀γ,jet γ 0 =
   algebraMap L[X] BaseField (liftPoly (F.scalar γ)))
  (h₃:∀γ,jet γ 3=algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:Cap4)(hC:Witness C D)(hs:Spans C W.front)
  (heps:1000*lamMode1 178363 (131071+M.overhead.toNat) L0<129*p7000)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (hprep:Γ_C.card≤1∨Prepared W jet Γ_C (lamMode1 178363 (131071+M.overhead.toNat) L0)):
  ((10000*Γ_C.card:ℕ):ℚ) ≤
   (Kcost1 178363 (131071+M.overhead.toNat) L0:ℚ)*(W.weight hC:ℚ):=by
 by_cases hsmall:Γ_C.card≤1
 · have hwe:(1:ℚ)≤(W.weight hC:ℚ):=by
    unfold Window.weight
    exact_mod_cast W.weight_pos hC
   have hK:=scaled_max_le_Kcost1 178363 (131071+M.overhead.toNat) L0 heps
   have hk':(10000:ℚ)≤(Kcost1 178363 (131071+M.overhead.toNat) L0:ℚ):=
    le_trans (le_trans (by norm_num:(10000:ℚ)≤10000*(89/10))
     (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hK
   push_cast
   exact mul_le_mul hk' (le_trans (by exact_mod_cast hsmall:(Γ_C.card:ℚ)≤1) hwe)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 replace hprep:=hprep.resolve_left hsmall
 have hΓ_empty:Γ_C≠ ∅ := by
  intro hh
  simp[hh] at hsmall
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
     (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1):=
  fun γ hγ=>exists_finPlace_of_jetPoint hC (jet γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) (h₃ γ)
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:Poly4,
   (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(lamMode1 178363 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
  have:=W.weight_pos hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:baseFieldEquivRatFunc
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X,h₃ γ]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[baseFieldEquivRatFunc_algebraMap];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:baseFieldEquivRatFunc
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=BaseField) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X,h₀ γ]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))=_
      exact baseFieldEquivRatFunc_algebraMap _
     rw[h0] at h;exact h
    have h89:=still W M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact mobile_price W M jet h₃ L0 hC hs heps
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
 unfold Window.weight
 have hK:=scaled_max_le_Kcost1 178363 k_deg L0 heps
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(Kcost1 178363 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
/- QuartzJet -/
section
open scoped Pointwise
open Koala7014.Bezout4Cap (na6u)
namespace Window
variable{C:Ideal Poly4}{D:ℕ}
def jet(L0:Cap4)(hp:1≤L0.1):Window where
 support:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 finite:=Support4Cap_finite _ _ _ _ _
 zero:=zero_mem_Support4Cap _ _ _ _ _
 value:=by simp[Support4Cap,hp]
theorem jet_front{L0:Cap4}(hp:1≤L0.1):(jet L0 hp).front=Slice L0:=by
 ext m
 simp[front,jet,Slice,Support4Cap,nag8,embed3]
theorem jet_generates{L0:Cap4}(hp:1≤L0.1)(hch:Chamber4 L0)
  {Q:Finset Poly4}(hdet:Quartz71.Curve.ShortFrame L0 Q):
  (jet L0 hp).generates Q:=by
 unfold generates terms
 rw[hdet,Finset.coe_image,Set.Finite.coe_toFinset]
 have he:Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 =
   (jet L0 hp).support:=by
  ext m
  simp[Koala7014.ShiftedBasis.Support4Cap,jet,Support4Cap]
  tauto
 rw[he]
variable(hC:Witness C D){L0:Cap4}(hch:Chamber4 L0)
lemma jet_sub_poles(hch:Chamber4 L0):
  poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0):=by
 let S₀:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=Support4Cap 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=zero_mem_Support4Cap _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=zero_mem_Support4Cap _ _ _ _ _
 obtain⟨hset2,hset1⟩:=na6u hch
 have h2S₀:(2:ℕ)•S₀=S₀+S₀:=by
  rw[succ_nsmul,one_nsmul]
 have h0_add:(0:Fin 4 →₀ ℕ)∈S₀+S₀:=by
  simpa using Set.add_mem_add h0₀ h0₀
 let:Finite (S₀+S₀):=(S₀.toFinite.add S₀.toFinite).to_subtype
 let:Finite (S₀+S₀+S₁):=((S₀+S₀).toFinite.add S₁.toFinite).to_subtype
 let:Finite (S₀+S₁):=(S₀.toFinite.add S₁.toFinite).to_subtype
 have hdiv2:poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC (h2S₀ ▸ hset2).symm,
   poleDivOfSet_add hC h0_add h0₁,poleDivOfSet_add hC h0₀ h0₀]
 have hdiv1:poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC hset1.symm,poleDivOfSet_add hC h0₀ h0₁]
 rw[hdiv2,hdiv1]
 abel
theorem jet_weight(hch:Chamber4 L0)(hp:1≤L0.1):
  deg4Cap C L0=((jet L0 hp).weight hC:ℚ):=by
 unfold weight pole
 unfold deg4Cap
 rw[affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.deg_sub,jet_sub_poles hC hch]
 rfl
end Window
end
end
end Quartz71.Census
/- QuartzPrepare -/
section
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Quartz71.Curve (Keep Model Family Admissible selectedJet eval_shift_selected)
theorem prepared_jet(keep:Keep)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5433)
  (L0:Cap4)(hch:Chamber4 L0)(hp:1≤L0.1)
  (hkeep:Admissible keep L0)(Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ):
  Γ_C.card≤1∨Prepared (Window.jet L0 hp) (selectedJet keep M F) Γ_C
   (lamMode1 178363 (131071+M.overhead.toNat) L0):=by
 let k_deg:ℕ:=131071+M.overhead.toNat
 let nodeL:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[liftPoly,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.mark γ (hΓ_sub hγ)).bad.support
   178363≤S_γ.card∧ ∀i∈S_γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  intro γ hγ
  refine⟨(F.mark γ (hΓ_sub hγ)).bad.agreement,fun i hi=> ?_⟩
  dsimp only[liftPoly,nodeL,wordL]
  rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
 obtain⟨Q,hdet,hB_factor⟩:=Quartz71.Curve.short_frame (h:=M.overhead.toNat)
  hnode_inj hch.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
 exact Or.inr ⟨Q,Window.jet_generates hp hch hdet,hB_factor⟩
end
end Quartz71.Census
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap)
open Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.spanning(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (keep:Keep){L0:Cap4}{C:Ideal Poly4}(hk:Admissible keep L0)
  (hch:Chamber4 L0)(hp:1≤L0.1)
  (heps:1000*lamMode1 178363 (131071+(B.natDegree-a)) L0<129*p7000)
  (hcore:Core C)(hspan:Spans C (Slice L0))
  (hv:∀z∈Γ, ∀f∈C,MvPolynomial.eval (point4 keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (Kcost1 178363 (131071+(B.natDegree-a)) L0:ℚ)*deg4Cap C L0:=by
 obtain⟨D,hC⟩:=hcore.witness
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).overhead:=by simp[model]
 have ht:(model r (B.natDegree-a)).overhead≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 rw[Window.jet_weight hC hch hp,←hm]
 refine window_price (Window.jet L0 hp) _ (fromInput h) hs ht
  (selectedJet keep _ (fromInput h)) (fun _=>rfl) (fun _=>rfl) L0 hC
  (by rwa[Window.jet_front]) (by rwa[hm]) Γ hΓ ?_
  (prepared_jet keep _ (fromInput h) hs ht L0 hch hp hk Γ hΓ)
 intro z hz f hf
 rw[fromInput_jet]
 exact hv z hz f hf
end Quartz71
end
end
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open scoped Pointwise
namespace Window
/- QuartzSegment -/
section
def segment(i:Fin 4)(n:ℕ):Set (Fin 4 →₀ ℕ):=Finsupp.single i '' Set.Iic n
instance (i:Fin 4) (n:ℕ):Finite (segment i n):=
 ((Set.finite_Iic n).image (Finsupp.single i)).to_subtype
lemma segment_zero(i:Fin 4)(n:ℕ):0∈segment i n:=by
 exact⟨0,Nat.zero_le _,Finsupp.single_zero _⟩
theorem segment_add(i:Fin 4)(a b:ℕ):segment i (a+b)=segment i a+segment i b:=by
 ext m
 constructor
 · rintro ⟨j,hj,rfl⟩
   change j≤a+b at hj
   refine⟨_,⟨min j a,Set.mem_Iic.mpr (min_le_right _ _),rfl⟩,
    _,⟨j-min j a,Set.mem_Iic.mpr (by omega),rfl⟩,?_⟩
   dsimp only
   rw[←Finsupp.single_add,Nat.add_sub_of_le (min_le_left _ _)]
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩
   exact⟨j+k,Nat.add_le_add hj hk,Finsupp.single_add _ _ _⟩
lemma segment_one(i:Fin 4):segment i 1={0,Finsupp.single i 1}:=by
 ext m
 constructor
 · rintro ⟨n,hn,rfl⟩
   change n≤1 at hn
   interval_cases n<;>simp
 · rintro (rfl|rfl)
   · exact segment_zero _ _
   · exact⟨1,Set.mem_Iic.mpr le_rfl,rfl⟩
def rectangle(d a:ℕ)(hd:1≤d):Window where
 support:=segment 0 d+segment 1 a
 finite:=(segment 0 d).toFinite.add (segment 1 a).toFinite
 zero:=by simpa using Set.add_mem_add (segment_zero 0 d) (segment_zero 1 a)
 value:=by
  have h:Finsupp.single (0:Fin 4) 1∈segment 0 d:=⟨1,hd,rfl⟩
  simpa using Set.add_mem_add h (segment_zero 1 a)
theorem rectangle_front{d:ℕ}(a:ℕ)(hd:1≤d):
  (rectangle d a hd).front=Rectangle d a:=by
 ext m
 constructor
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
   have h₀:=DFunLike.congr_fun he 0
   have h₁:=DFunLike.congr_fun he 1
   have h₂:=DFunLike.congr_fun he 2
   simp[embed3] at h₀ h₁ h₂
   exact⟨h₀ ▸ hj,h₁ ▸ hk,h₂.symm⟩
 · rintro ⟨hj,hk,hl⟩
   refine⟨_,⟨m 0,hj,rfl⟩,_,⟨m 1,hk,rfl⟩,?_⟩
   simp[embed3,hl]
variable{C:Ideal Poly4}{D:ℕ}(hC:Witness C D)
lemma segment_cost(i:Fin 4)(n:ℕ){h:ℕ}(hb:PoleBound C i h):
  Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivOfSet hC (segment i n))≤ ↑(n*h):=by
 induction n with
 | zero=>
  let:Finite (segment i 0+segment i 0):=
   ((segment i 0).toFinite.add (segment i 0).toFinite).to_subtype
  have he:=poleDivOfSet_congr hC (segment_add i 0 0)
  rw[poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _)] at he
  have hd:=congrArg (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))) he
  rw[Divisor.deg_add] at hd
  simp only[Nat.zero_add,Nat.zero_mul,Nat.cast_zero] at *
  omega
 | succ n ih=>
  let:Finite (segment i n+segment i 1):=
   ((segment i n).toFinite.add (segment i 1).toFinite).to_subtype
  rw[poleDivOfSet_congr hC (segment_add i n 1),
   poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _),
   poleDivOfSet_congr hC (segment_one i),Divisor.deg_add,Nat.succ_mul n h,Nat.cast_add]
  exact add_le_add ih (hb D hC)
theorem rectangle_cost{d H T:ℕ}(a:ℕ)(hd:1≤d)
  (hu:PoleBound C 0 H)(ht:PoleBound C 1 T):
  (rectangle d a hd).weight hC≤ ↑(d*H+a*T):=by
 let:Finite (segment 0 d+segment 1 a):=
  ((segment 0 d).toFinite.add (segment 1 a).toFinite).to_subtype
 unfold weight pole
 change Divisor.deg _ _ (poleDivOfSet hC (segment 0 d+segment 1 a))≤_
 rw[poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _),Divisor.deg_add,Nat.cast_add]
 exact add_le_add (segment_cost hC _ _ hu) (segment_cost hC _ _ ht)
end
/- QuartzExpand -/
section
theorem mem_terms{W:Window}{P:Poly4}:P∈W.terms↔
  ∃m∈W.support,MvPolynomial.monomial m (1:BaseField)=P:=by
 simp[terms,Finset.mem_image,Set.Finite.mem_toFinset]
abbrev line(d:ℕ) (hd:1≤d):=jet (d,0,0,0) hd
theorem line_support{d:ℕ}(hd:1≤d):
  (line d hd).support=segment 0 d:=by
 ext m
 constructor
 · rintro ⟨h₃,h₂,h₁,hw,hu⟩
   dsimp only at h₃ h₂ h₁ hw hu
   refine⟨m 0,Set.mem_Iic.mpr (by omega),?_⟩
   ext i
   fin_cases i<;>simp<;>omega
 · rintro ⟨j,hj,rfl⟩
   change j≤d at hj
   simp[line,jet,Support4Cap,hj]
def expand(Q:Finset Poly4)(a:ℕ):Finset Poly4:=
 (Q ×ˢ Finset.range (a+1)).image (fun p=>p.1*MvPolynomial.X (1:Fin 4)^p.2)
lemma mem_expand{Q:Finset Poly4}{P:Poly4}{a:ℕ}:
  P∈expand Q a↔ ∃R∈Q, ∃j≤a,R*MvPolynomial.X (1:Fin 4)^j=P:=by
 simp[expand,Finset.mem_image,and_assoc]
lemma rectangle_terms{d:ℕ}(hd:1≤d)(a:ℕ):
  (rectangle d a hd).terms=expand (line d hd).terms a:=by
 ext P
 rw[mem_terms,mem_expand]
 constructor
 · rintro ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,rfl⟩
   refine⟨_,(line d hd).term_mem (m:=m) (by rwa[line_support]),j,hj,?_⟩
   exact(MvPolynomial.monomial_add_single).symm
 · rintro ⟨R,hR,j,hj,rfl⟩
   obtain⟨m,hm,rfl⟩:=mem_terms.mp hR
   rw[line_support] at hm
   exact⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,MvPolynomial.monomial_add_single⟩
lemma span_expand_le{Q R:Finset Poly4}(a:ℕ)
  (hle:Submodule.span BaseField (Q:Set Poly4)≤Submodule.span BaseField (R:Set Poly4)):
  Submodule.span BaseField (expand Q a:Set Poly4) ≤
   Submodule.span BaseField (expand R a:Set Poly4):=by
 rw[Submodule.span_le]
 intro P hP
 obtain⟨U,hY,j,hj,rfl⟩:=mem_expand.mp hP
 have hY':=hle (Submodule.subset_span (a:=U) hY)
 exact Submodule.span_induction
  (p:=fun U _=>U*MvPolynomial.X (1:Fin 4)^j ∈
   Submodule.span BaseField (expand R a:Set Poly4))
  (fun X₀ hX=>Submodule.subset_span (mem_expand.mpr ⟨X₀,hX,j,hj,rfl⟩))
  (by rw[zero_mul];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[add_mul];exact Submodule.add_mem _ hx hy)
  (fun r _ _ hx=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ r hx) hY'
theorem rectangle_generates{d:ℕ}{hd:1≤d}{Q:Finset Poly4}(a:ℕ)
  (hQ:(line d hd).generates Q):
  (rectangle d a hd).generates (expand Q a):=by
 unfold generates at *
 rw[rectangle_terms]
 exact le_antisymm (span_expand_le a hQ.le) (span_expand_le a hQ.ge)
theorem eval_line{d:ℕ}{hd:1≤d}{Q:Finset Poly4}
  (hQ:(line d hd).generates Q){P:Poly4}(hP:P∈Q)
  {x y:Fin 4→BaseField}(hxy:x 0=y 0):
  MvPolynomial.aeval x P=MvPolynomial.aeval y P:=by
 have hm:P∈Submodule.span BaseField ((line d hd).terms:Set Poly4):=by
  rw[←hQ]
  exact Submodule.subset_span hP
 refine Submodule.span_induction
  (p:=fun R _=>MvPolynomial.aeval x R=MvPolynomial.aeval y R)
  ?_ (by simp) (fun _ _ _ _ hx hy=>by simp only[map_add,hx,hy])
  (fun r _ _ hx=>by simp only[map_smul,hx]) hm
 intro R hR
 obtain⟨m,hm,rfl⟩:=mem_terms.mp hR
 rw[line_support] at hm
 obtain⟨j,_,rfl⟩:=hm
 rw[←MvPolynomial.X_pow_eq_monomial]
 simp[hxy]
end
end Window
end
end Quartz71.Census
end
section
set_option maxRecDepth 10000
/- QuartzScale -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Curve.cost_rectangle{T k:ℕ}{L0:Cap4}(hlam:lamMode1 T k L0≤18720360):
  1000*lamMode1 T k L0<129*p7000∧Kcost1 T k L0≤89000:=by
 exact Curve.cost_low hlam
theorem Census.Prepared.rectangle{d n:ℕ}(A:ℕ){hd:1≤d}
  {x:K→Fin 4→BaseField}(hx:∀z,x z 0=rectPoint g z 0)
  (hp:Prepared (Window.line d hd) x Γ n):
  Prepared (Window.rectangle d A hd) (rectPoint g) Γ n:=by
 obtain⟨Q,hQ,he⟩:=hp
 refine⟨_,Window.rectangle_generates A hQ,?_⟩
 intro z hz
 obtain⟨g₀,hg₀⟩:=he z hz
 refine⟨g₀,?_⟩
 intro R hR
 obtain⟨P,hP,j,_,rfl⟩:=Window.mem_expand.mp hR
 obtain⟨q,hq,heq⟩:=hg₀ P hP
 refine⟨q*Polynomial.C ((algebraMap K L (σ z))^j),
  (Polynomial.natDegree_mul_C_le _ _).trans hq,?_⟩
 rw[map_mul,Window.eval_line hQ hP (hx z).symm,heq,map_pow,aeval_X]
 change algebraMap (Polynomial L) BaseField (g₀*q) *
  (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (σ z))))^j=_
 rw[map_mul _ g₀ q,map_mul _ g₀ (q*_),
  map_mul _ q (Polynomial.C _),map_pow Polynomial.C,map_pow,mul_assoc]
theorem consume_rectangle_price{c k h:ℕ}{v:ℤ}
  (hp:((10000*c:ℕ):ℚ)≤(k:ℚ)*(v:ℚ))
  (hv:v≤(h:ℤ)):10000*c≤k*h:=by
 have hv':(v:ℚ)≤(h:ℚ):=by exact_mod_cast hv
 exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
end Quartz71
end
end
/- QuartzRectJet -/
section
set_option profiler true
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.rect_prepared(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d:ℕ}(A:ℕ)(hd:1≤d)
  (hs:0≤(model r (B.natDegree-a)).overhead)
  (ht':(model r (B.natDegree-a)).overhead≤5433):
  Γ.card≤1∨Prepared (Window.rectangle d A hd) (rectPoint g) Γ
   (lamMode1 178363 (131071+(model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)):=by
 let x:=selectedJet value _ (fromInput h)
 have he:∀z,x z 0=rectPoint g z 0:=by
  intro z
  dsimp only[x]
  rw[fromInput_jet]
  rfl
 have hc:Chamber4 (d,0,0,0):=
  ⟨Nat.le_refl _,Nat.zero_le _,le_rfl,le_rfl⟩
 have ha:Admissible value (d,0,0,0):=⟨.inr rfl,.inr rfl⟩
 let m:=lamMode1 178363 (131071+(model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)
 have hmap:Prepared (Window.line d hd) x Γ m →
   Prepared (Window.rectangle d A hd) (rectPoint g) Γ m:=
  Prepared.rectangle (hd:=hd) (x:=x) (Γ:=Γ) (g:=g) A he
 exact Or.imp_right hmap (prepared_jet value _ (fromInput h) hs ht' (d,0,0,0) hc hd ha Γ hΓ)
end Quartz71
end
end
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzRectUpper -/
section
theorem Input.rectangle_Kcost(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d A H T:ℕ}{C:Ideal Poly4}(hd:1≤d)
  (heps:1000*lamMode1 178363 (131071+(B.natDegree-a)) (d,0,0,0)<129*p7000)
  (hcore:Core C)(hspan:Spans C (Rectangle d A))
  (hu:PoleBound C 0 H)(ht:PoleBound C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (rectPoint g z) f=0):
  10000*Γ.card≤Kcost1 178363 (131071+(B.natDegree-a)) (d,0,0,0)*(d*H+A*T):=by
 obtain⟨D,hC⟩:=hcore.witness
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).overhead:=by simp[model]
 have ht':(model r (B.natDegree-a)).overhead≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 rw[←hm]
 refine consume_rectangle_price (c:=Γ.card) (k:=Kcost1 178363 (131071+(model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)) (h:=d*H+A*T) (v:=(Window.rectangle d A hd).weight hC) ?_
  (Window.rectangle_cost hC A hd hu ht)
 refine window_price (Window.rectangle d A hd) _ (fromInput h) hs ht'
  (rectPoint g) (fun _=>rfl) ?_ (d,0,0,0) hC
  (by rw[Window.rectangle_front];exact hspan) (by rw[hm];exact heps) Γ hΓ (fun z hz f hf=>hv z hz f hf) ?_
 · intro z
   change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)) =
    algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (z-0)))
   rw[sub_zero]
 · exact h.rect_prepared hΓ A hd hs ht'
end
/- QuartzRectangle -/
section
theorem Input.rectangle(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {A H T:ℕ}{C:Ideal Poly4}(hcore:Core C)(hspan:Spans C (Rectangle 1000 A))
  (hu:PoleBound C 0 H)(ht:PoleBound C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (rectPoint g z) f=0):
  10000*Γ.card≤89000*(1000*H+A*T):=by
 have hk:131071+(B.natDegree-a)≤136504:=by have:=h.upper;omega
 obtain⟨heps,hcost⟩:=Curve.cost_rectangle
  ((Curve.lam_mono (T:=178363) (L0:=(1000,0,0,0)) hk).trans (by decide))
 exact(h.rectangle_Kcost (d:=1000) hΓ (by decide) heps hcore hspan hu ht hv).trans
  (Nat.mul_le_mul_right _ hcost)
end
end Quartz71
end
end
end
/- IrisGeoLabels -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open Soft.Twist (σ)
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
variable{g:Decoders}{w z:K}{t:Finset K}{h:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
def label:K →+* Ω:=
 (algebraMap BaseField Ω).comp ((algebraMap (Polynomial L) BaseField).comp
  (Polynomial.C.comp (algebraMap K L)))
theorem label_injective:Function.Injective label:=label.injective
theorem third(g:Decoders)(w z:K):point g w z 3=label z-label w:=
 map_sub label z w
private theorem lbl(n:ℕ)(x:K):
  algebraMap BaseField Ω ((algebraMap (Polynomial L) BaseField
   (Polynomial.C (algebraMap K L x)))^n)=label (x^n):=by
 rw[map_pow]
 exact(map_pow label x n).symm
private theorem fifth_slot(a b c d e:BaseField):
  (![a,b,c,d,e]:Fin 5→BaseField) 4=e:=rfl
theorem fourth(g:Decoders)(w z:K):point g w z 4=label (σ z)-label (σ w):=by
 unfold point physicalPoint
 rw[fifth_slot,lbl]
 rw[←map_sub,←map_sub]
 rfl
def jetMap(keep:Keep)(w:K):Fin 4→R:=
 ![MvPolynomial.X 0,if keep.first then MvPolynomial.X 1 else 0,
  if keep.second then MvPolynomial.X 2 else 0,MvPolynomial.X 3+MvPolynomial.C (label w)]
def rectMap(w:K):Fin 4→R:=
 ![MvPolynomial.X 0,MvPolynomial.X 4+MvPolynomial.C (label (σ w)),0,
  MvPolynomial.X 3+MvPolynomial.C (label w)]
theorem jet_actual(g:Decoders)(w z:K)(keep:Keep)(i:Fin 4):
  aeval (point g w z) (jetMap keep w i)=algebraMap BaseField Ω (point4 keep g z i):=by
 fin_cases i
 · exact MvPolynomial.aeval_X (point g w z) 0
 · by_cases h:keep.first=true
   · simp[jetMap,point4,h,point,physicalPoint]
   · simp[jetMap,point4,h]
 · by_cases h:keep.second=true
   · simp[jetMap,point4,h,point,physicalPoint]
   · simp[jetMap,point4,h]
 · change aeval (point g w z) (MvPolynomial.X 3+MvPolynomial.C (label w))=label z
   rw[map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,third]
   exact sub_add_cancel _ _
theorem rect_actual(g:Decoders)(w z:K)(i:Fin 4):
  aeval (point g w z) (rectMap w i)=algebraMap BaseField Ω (rectPoint g z i):=by
 fin_cases i
 · exact MvPolynomial.aeval_X (point g w z) 0
 · change aeval (point g w z) (MvPolynomial.X 4+MvPolynomial.C (label (σ w)))=label (σ z)
   rw[map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,fourth]
   exact sub_add_cancel _ _
 · simp[rectMap,rectPoint]
 · change aeval (point g w z) (MvPolynomial.X 3+MvPolynomial.C (label w))=label z
   rw[map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,third]
   exact sub_add_cancel _ _
theorem jet_injective(g:Decoders)(keep:Keep):Function.Injective (point4 keep g):=
 fun _ _ h=>Quartz71.Curve.label_inj keep g (congrFun h 3)
theorem rect_injective(g:Decoders):Function.Injective (rectPoint g):=
 fun _ _ h=>Quartz71.Curve.label_inj Quartz71.Curve.value g (congrFun h 3)
theorem single_standard(i:Fin 5):MvPolynomial.X i∈standard (Fin 5) Ω:=by
 simp[standard,MvPolynomial.mem_restrictTotalDegree]
theorem affine_standard(i:Fin 5)(c:Ω):MvPolynomial.X i+MvPolynomial.C c∈standard (Fin 5) Ω:=
 Submodule.add_mem _ (single_standard i) (by simp[standard,MvPolynomial.mem_restrictTotalDegree])
theorem jet_linear(w:K)(keep:Keep)(i:Fin 4):jetMap keep w i∈standard (Fin 5) Ω:=by
 fin_cases i
 · exact single_standard _
 · by_cases h:keep.first=true<;>simp[jetMap,h,single_standard]
 · by_cases h:keep.second=true<;>simp[jetMap,h,single_standard]
 · exact affine_standard _ _
theorem rect_linear(w:K)(i:Fin 4):rectMap w i∈standard (Fin 5) Ω:=by
 fin_cases i
 · exact single_standard _
 · exact affine_standard _ _
 · exact Submodule.zero_mem _
 · exact affine_standard _ _
theorem Packet.input(p:Packet g w t h)(hl:980≤h)(hu:h≤5433):
  ∃r B V F a,Quartz71.Input r g t B V F a w∧B.natDegree-a=h:=by
 obtain⟨r,B,V,F,a,hc,hh,he,_⟩:=p
 exact⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end Iris71.Geo
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
namespace Quartz71.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (na68 one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)
def onPlane:Poly4 →ₐ[BaseField] Poly4:=aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma onPlane_fixed{P:Poly4}(hP:P.degreeOf 2=0):onPlane P=P:=by
 classical
 have hmem:∀m∈P.support,m 2=0:=by
  intro m hm
  rw[degreeOf_eq_sup] at hP
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f:=fun t:Fin 4 →₀ ℕ=>t 2) hm).trans hP.le)
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,hmem _ hm]
 simp[onPlane,algebraMap_eq]
lemma van_plane(P:Poly4):MvPolynomial.X 2∣P-onPlane P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>simp[onPlane]
 | add p q hp hq=>rw[map_add,add_sub_add_comm];exact dvd_add hp hq
 | mul_X p k hp=>
  have hk:(MvPolynomial.X 2:Poly4)∣MvPolynomial.X k-onPlane (MvPolynomial.X k):=by
   fin_cases k<;>simp[onPlane]
  rw[map_mul]
  convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
   (dvd_mul_of_dvd_right hk (onPlane p)) using 1
  ring
def surface(f:Poly4):=Ideal.span {MvPolynomial.X 2,f}
lemma surface_mem{f:Poly4}(hplane:onPlane f=f)(Q:Poly4):
  Q∈surface f↔f∣onPlane Q:=by
 have he:surface f=Ideal.span {MvPolynomial.X 2}⊔Ideal.span {f}:=by
  rw[surface,Ideal.span_insert,sup_comm]
 rw[he]
 constructor
 · intro h
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
   obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp ha
   obtain⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
   have hv:onPlane (MvPolynomial.X 2)=0:=by simp[onPlane]
   rw[map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
   exact dvd_mul_right _ _
 · intro h
   have h1:=Ideal.mem_span_singleton.mpr (van_plane Q)
   have h2:=Ideal.mem_span_singleton.mpr h
   exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma surface_prime{f:Poly4}(hf:Irreducible f)(hplane:onPlane f=f):
  (surface f).IsPrime:=by
 have hp:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
 constructor
 · intro htop
   have hu:=(surface_mem hplane 1).mp (by rw[htop];trivial)
   rw[map_one] at hu
   exact hf.not_isUnit (isUnit_of_dvd_one hu)
 · intro a b hab
   rw[surface_mem hplane,map_mul] at hab
   rw[surface_mem hplane,surface_mem hplane]
   exact hp.dvd_or_dvd hab
lemma surface_min{f:Poly4}(hf:Irreducible f)(hplane:onPlane f=f):
  (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (surface f):=
 ⟨⟨surface_prime hf hplane,le_rfl⟩,fun _ h _=>h.2⟩
lemma surface_proper{f:Poly4}(hf:f≠0)(hplane:onPlane f=f):
  ¬ MvPolynomial.X 2∣f:=by
 rintro ⟨a,ha⟩
 apply hf
 calc
  f= onPlane f:=hplane.symm
  _=0:=by rw[ha,map_mul];simp[onPlane]
lemma surface_cut_degrees{f g:Poly4}(hf:Irreducible f)
  (hplane:onPlane f=f)(hg:g∉surface f){x y:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  (T:Finset (Ideal Poly4))
  (hT:∀C∈T,(surface f⊔Ideal.span {g}).IsMinimalPrime C)
  (v:Class4)(hv:Chamber4 v.1):
  ∑C∈T,curveDeg4 C v≤(I4 x y nag9 v:ℚ):=by
 let P:=surface f
 have hP:=surface_prime hf hplane
 have hmin:=surface_min hf hplane
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hn:=surface_proper hf.ne_zero hplane
 obtain⟨hd,hnd⟩:=minimalPrime_pair_dim2 hir hn hmin
 let cs:Fin 4→ Class4:= ![v,y,unitClass4,unitClass4]
 have hcov:CoversCoords4 cs:=coversCoords4_of_unit (i:=2) (by simp[cs,leClass4,leCap4])
 have hc:∀i,Chamber4 (cs i).1:=fun i=>by
  fin_cases i<;>first | exact hv | exact hy | exact chamber4_unit
 have hdiv:=na2v hcov P {0} 1 hP (by decide) (by simpa using hd)
  g (by simpa[cs] using hgy) hg T id (fun _=>1) (Set.injOn_id _)
  (fun C hC=>⟨hT C hC,one_le_lengthAt4 (hT C hC)⟩)
 have hsum: ∑C∈T,((1:ℕ):ℚ)*mixedDeg4 cs C {0}= ∑C∈T,curveDeg4 C v:=by
  refine Finset.sum_congr rfl fun C hC=> ?_
  rw[Nat.cast_one,one_mul]
  have hdim:=(minimalPrime_surfCut_dim1 hP hd hnd hg (hT C hC)).1
  exact na2I hdim hc
   (by simp[cs,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4])
 dsimp only[id] at hdiv
 rw[hsum,show insert (1:Fin 4) ({0}:Finset (Fin 4))={0,1} by decide] at hdiv
 have hb:=sum_surfs_mixedDeg4_le_I4 naW6 hx hv hy hir hn na1i hfx
  {P} (fun S hS=>by rw[Finset.mem_singleton.mp hS];exact hmin)
 rw[Finset.sum_singleton,na1M,nbf4,nbf3] at hb
 exact hdiv.trans hb
lemma coordinate_free{C:Ideal Poly4}(hC:C.IsPrime)
  {a b:Fin 4→BaseField}(ha:C≤pointKer4 a)(hb:C≤pointKer4 b)
  {i:Fin 4}(hab:a i≠b i):
  ∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X i) f∉C:=by
 intro f
 induction hdeg:f.natDegree using Nat.strong_induction_on generalizing f with
 | ind n ih=>
  intro hf h
  have hev:f.eval (a i)=0:=by
   have h0:=RingHom.mem_ker.mp (ha h)
   have he:MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i) f)=f.eval (a i):=by
    clear hdeg ih hf h h0 n
    induction f using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n r=>simp[Polynomial.eval_monomial]
   rwa[he] at h0
  obtain⟨g,hg⟩:=Polynomial.dvd_iff_isRoot.mpr hev
  rw[hg,map_mul] at h
  rcases hC.mem_or_mem h with h1|h2
  · have hb0:=RingHom.mem_ker.mp (hb h1)
    simp only[map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
     MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hb0
    exact hab hb0.symm
  · have hg0:g≠0:=fun he=>hf (by rw[hg,he,mul_zero])
    have hd:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (a i)) hg0
    rw[←hg,Polynomial.natDegree_X_sub_C] at hd
    exact ih g.natDegree (by omega) g rfl hg0 h2
theorem selZ_inj(keep:Keep)(M:Model){Γ:Finset K}(F:Family M Γ):
  Function.Injective fun γ=>selectedJet keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField he
 exact sub_left_inj.mp hm
lemma selY_inj(keep:Keep)(M:Model){Γ:Finset K}(F:Family M Γ):
  Set.InjOn (fun γ=>selectedJet keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
  IsFractionRing.injective (Polynomial L) BaseField he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge(x y:Class4)(l:Cap4)(R:ℕ):ℤ:=
 10000*I4 x y nag9 nag9+10000*I4 x y nag9 UClass4 +
 (R:ℤ)*I4 x y nag9 (l,0)
theorem curve_count(keep:Keep)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hlo:0≤M.overhead)(hhi:M.overhead≤5433)
  {f g:Poly4}(hf:Irreducible f)(hp:onPlane f=f)(hg:onPlane g=g)(hnd:¬f∣g)
  {x y:Class4}(hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  {l:Cap4}(hkeep:Admissible keep l)(hch:Chamber4 l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*lamMode1 178363 (131071+M.overhead.toNat) l<129*p7000)
  (hk:Kcost1 178363 (131071+M.overhead.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y nag9 UClass4<(p7000:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (selectedJet keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (selectedJet keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=surface_prime hf hp
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hgP:g∉surface f:=by rw[surface_mem hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
 let J:=surface f⊔Ideal.span {g}
 let Q (γ:K):=selectedJet keep M F γ
 let pts (C:Ideal Poly4):=Δ.filter fun γ=>C≤pointKer4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤pointKer4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[surface,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,selectedJet,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(pointKer4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.overhead.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*curveDeg4 C nag9+10000*curveDeg4 C UClass4 +
    (R:ℚ)*curveDeg4 C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
  have hnonneg (v:Class4):0≤curveDeg4 C v:=
   mixedDeg4_nonneg _ C {0} (by simpa using hc1)
  have hJ:=hnonneg nag9
  have hV:=hnonneg UClass4
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [na68 hc.isPrime hc1 hc0 ha hx3]
    · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤pointKer4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤pointKer4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=coordinate_free hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (selZ_inj keep M F h))
  have hy0:=coordinate_free hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (selY_inj keep M F (hsub ha) (hsub hb) h))
  have hdeg:curveDeg4 C UClass4<(p7000:ℚ):=by
   have h:=surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J surface;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=isolatedCurve22J_of_minimalPrime (k:=0) (L0:=l)
   hch hpos (by
    change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857
    simp) hc.isPrime hc1 hz hy0 hdeg
   naW6 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   na1i hfx hgy hc
  have hi':=selected_jet keep M F hlo hhi l C hkeep (retune (T':=178363) (k':=131071+M.overhead.toNat) hi heps)
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[na8e hc1 hch] at hi'
  push_cast at hi'
  have hkk:(Kcost1 178363 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
  have hll:=mul_le_mul_of_nonneg_right hkk hL
  unfold k at hll
  linarith
 have hb:(Δ.card:ℚ)≤ ∑C∈T,((pts C).card:ℚ):=by
  exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
 have ht:=Finset.sum_le_sum hone
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at ht
 have hc:10000*(Δ.card:ℚ)≤(charge x y l R:ℚ):=by
  unfold charge
  push_cast
  linarith [hdv nag9 naW6,hdv UClass4 chamber4_U,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end Quartz71.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
variable{d e l R:ℕ}{P:Poly4}
theorem value_class(h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)
  (hd:P.degreeOf 0≤d)(he:P.degreeOf 3≤e):
  HasCap4 P ((d,0,0,0),e):=by
 intro m hm
 have h0:=(le_degreeOf_of_mem_support 0 hm).trans hd
 have h1:=(le_degreeOf_of_mem_support 1 hm).trans h₁.le
 have h2:=(le_degreeOf_of_mem_support 2 hm).trans h₂.le
 have h3:=(le_degreeOf_of_mem_support 3 hm).trans he
 exact⟨h3,h2,by omega,by omega,by change m 0+m 1+m 2≤d;omega⟩
theorem value_proper(hp:P≠0)(h₁:P.degreeOf 1=0):¬ MvPolynomial.X 1∣P:=by
 rintro ⟨f,hf⟩
 have hn:f≠0:=fun h=>hp (hf.trans (by rw[h,mul_zero]))
 rw[hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
 simp at h₁
theorem value_charge(d e l R:ℕ):
  charge (ray2,0) ((d,0,0,0),e) (l,0,0,0) R =
   10000*(d:ℤ)+10000*(e:ℤ)+(R:ℤ)*l*e:=by
 simp[charge,I4,M4,M4Z,cap4Z,ray2,nag9,UClass4]
 ring
theorem value_plane(M:Model)(G:Family M t)(hlo:0≤M.overhead)
  (hhi:M.overhead≤5433)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*lamMode1 178363 (131071+M.overhead.toNat) (l,0,0,0)<129*p7000)
  (hk:Kcost1 178363 (131071+M.overhead.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (selectedJet value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:Poly4):=prime_X.irreducible
 have hy:Chamber4 (((d,0,0,0),e):Class4).1:=by simp[Chamber4]
 have hfix:onPlane (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[onPlane]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (ray2,0) ((d,0,0,0),e) nag9 UClass4<(p7000:ℤ):=by
  simpa[I4,M4,M4Z,cap4Z,ray2,nag9,UClass4] using hdp
 have hx:Chamber4 ((ray2,0):Class4).1:=na8b
 have hv':∀z∈Γ,eval (selectedJet value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=curve_count value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
  (value_proper hp h₁) hx hy na6g (value_class h₁ h₂ hd he) hkeep
  (by simp[Chamber4]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[value_charge] at h
 exact_mod_cast h
end Curve
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- QuartzLinear -/
section
open Finset Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
section Transfer
open Matrix
variable{R E D ι:Type*} [CommRing R][Field E][Field D][Fintype ι][DecidableEq ι]
theorem specialize_kernel{j:R →+* E}(hj:Function.Injective j)(ρ:R →+* D)
  (A:Matrix ι ι R){v:ι→E}(hne:v≠0)(hv:(A.map j) *ᵥ v=0):
  ∃w≠0,(A.map ρ) *ᵥ w=0:=by
 have hd:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
 apply Matrix.exists_mulVec_eq_zero_iff.mpr
 have hz:=hj (((j.map_det A).trans hd).trans (map_zero j).symm)
 exact(ρ.map_det A).symm.trans (by rw[hz,map_zero])
end Transfer
section Linear
variable{k:ℕ}
private abbrev Grid(k:ℕ):=Fin k ⊕ Fin k
private def rows{R:Type*} [CommRing R](s y:Grid k→R):
  Matrix (Grid k) (Grid k) R:=
 Matrix.of fun i=>Sum.elim
  (fun j:Fin k=>y i*s i^j.val)
  (fun j:Fin k=>s i^j.val)
private theorem rows_map{R E:Type*} [CommRing R][CommRing E]
  (s y:Grid k→R)(j:R →+* E):
  (rows s y).map j=rows (j ∘ s) (j ∘ y):=by
 ext i b
 cases b<;>simp only[Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
  Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem rows_mul{R:Type*} [CommRing R](s y v:Grid k→R)(i:Grid k):
  (rows s y).mulVec v i =
   y i*(∑j:Fin k,s i^j.val*v (.inl j)) +
    ∑j:Fin k,s i^j.val*v (.inr j):=by
 rw[Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
 simp only[Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem rows_injective{E:Type*} [Field E]{s y v:Grid k→E}{d:E}
  (hl:Function.Injective (fun j:Fin k=>s (.inl j)))
  (hr:Function.Injective (fun j:Fin k=>s (.inr j)))
  (he:∀j,y (.inl j)=d)(hne:∀j,y (.inr j)≠d)
  (hv:(rows s y).mulVec v=0):v=0:=by
 have ha:(fun j:Fin k=>d*v (.inl j)+v (.inr j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
  intro i
  have h:=congrFun hv (.inl i)
  rw[rows_mul,he,mul_sum] at h
  simp only[mul_add,sum_add_distrib]
  simpa only[Pi.zero_apply,mul_left_comm d] using h
 have hb:(fun j:Fin k=>v (.inl j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
  intro i
  have h:=congrFun hv (.inr i)
  rw[rows_mul,Pi.zero_apply] at h
  have hc: ∑j:Fin k,s (.inr i)^j.val*(d*v (.inl j)+v (.inr j))=0:=by
   simp only[show ∀j:Fin k,d*v (.inl j)+v (.inr j)=0 from fun j=>congrFun ha j,
    mul_zero,sum_const_zero]
  simp only[mul_add,sum_add_distrib,←mul_left_comm d,←mul_sum] at hc
  apply(mul_eq_zero.mp (show(y (.inr i)-d) *
    (∑j:Fin k,s (.inr i)^j.val*v (.inl j))=0 by
   rw[sub_mul]
   exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
  exact sub_ne_zero.mpr (hne i)
 ext j
 cases j with
 | inl j=>exact congrFun hb j
 | inr j=>
  have h:d*v (.inl j)+v (.inr j)=0:=congrFun ha j
  simpa only[show v (.inl j)=0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem rows_kernel{E:Type*} [Field E]{s y:Grid k→E}
  {P Q:Polynomial E}(hp:P.natDegree<k)(hq:Q.natDegree<k)
  (hn:P≠0∨Q≠0)
  (hv:∀j,y j*P.eval (s j)+Q.eval (s j)=0):
  ∃v≠0,(rows s y).mulVec v=0:=by
 let v:Grid k→E:=Sum.elim (fun j=>P.coeff j.val) (fun j=>Q.coeff j.val)
 refine⟨v,?_,?_⟩
 · intro h
   rcases hn with hn|hn
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
 · funext i
   rw[rows_mul,Pi.zero_apply]
   have h:=hv i
   rw[eval_eq_sum_range' hp,eval_eq_sum_range' hq,←Fin.sum_univ_eq_sum_range,
    ←Fin.sum_univ_eq_sum_range] at h
   simpa only[v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem choose_distinct{Γ:Finset K}(h:k≤Γ.card):
  ∃f:Fin k→K,Function.Injective f∧ ∀i,f i∈Γ:=by
 obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin k)≤Fintype.card Γ by simpa using h)
 exact⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective,fun i=>(f i).property⟩
theorem linear_split{e:ℕ}{P Q:Polynomial XField}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,physical (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  SplitAt r g Γ e:=by
 intro i
 by_contra! hbad
 obtain⟨l,hl,hleft⟩:=choose_distinct (k:=e+1) hbad.1
 obtain⟨m,hm,hright⟩:=choose_distinct (k:=e+1) hbad.2
 let z:Grid (e+1)→K:=Sum.elim l m
 have hz (j):z j∈Γ:=by
  cases j with
  | inl j=>exact(mem_filter.mp (hleft j)).1
  | inr j=>exact(mem_filter.mp (hright j)).1
 let s (j):=C (algebraMap K L (z j))
 let y (j):=liftPoly (g (z j))
 let ρ:=evalRingHom (algebraMap K L (P1.node i))
 let ι:=algebraMap (Polynomial L) XField
 have hs:ι ∘ s=seed ∘ z:=by
  funext j
  exact RatFunc.algebraMap_C _
 obtain⟨v,hv₀,hv₁⟩:=rows_kernel (s:=seed ∘ z) (y:=ι ∘ y)
  (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j=>hv (z j) (hz j))
 rw[←hs,←rows_map] at hv₁
 obtain⟨u,hu₀,hu₁⟩:=specialize_kernel (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
 rw[rows_map] at hu₁
 have hse (j):(ρ ∘ s) j=algebraMap K L (z j):=eval_C
 have hye (j):(ρ ∘ y) j=algebraMap K L ((g (z j)).eval (P1.node i)):=
  eval_map_apply _ _
 refine hu₀ (rows_injective (d:=algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
 · intro x y h
   simp only[hse] at h
   exact hl ((algebraMap K L).injective h)
 · intro x y h
   simp only[hse] at h
   exact hm ((algebraMap K L).injective h)
 · intro j
   rw[hye]
   exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
 · intro j h
   rw[hye] at h
   exact(mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.linear_value(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {e:ℕ}(he:1≤e){P Q:Polynomial XField}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,physical (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  Γ.card<7*e:=
 h.lt_seven hΓ he (linear_split hP hQ hn hv)
end Linear
end
/- QuartzSlices -/
section
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{d:Fin 4 →₀ ℕ}{i j:ℕ}
theorem seed_frob(z:K):seed (σ z)=seed z^p:=by
 change seed (z^p)=seed z^p
 simp only[seed,map_pow]
def tag(d:Fin 4 →₀ ℕ):ℕ:=d 2+p*d 3
def seedDegree(H:Law):ℕ:=degreeOf 2 H+p*degreeOf 3 H
def sliceSupport(H:Law)(i j:ℕ):=
 H.support.filter fun d=>d 0=i∧d 1=j
def slice(H:Law)(i j:ℕ):Polynomial XField:=
 ∑d∈sliceSupport H i j,Polynomial.monomial (tag d) (H.coeff d)
theorem slice_degree(H:Law)(i j:ℕ):(slice H i j).natDegree≤ seedDegree H:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hs:d∈H.support:=(mem_filter.mp hd).1
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
   (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem tag_inj(h:degreeOf 2 H<p):Set.InjOn tag (sliceSupport H i j):=by
 intro u hu v hv he
 obtain⟨hu,hu₀,hu₁⟩:=mem_filter.mp hu
 obtain⟨hv,hv₀,hv₁⟩:=mem_filter.mp hv
 have hu₂:=(le_degreeOf_of_mem_support 2 hu).trans_lt h
 have hv₂:=(le_degreeOf_of_mem_support 2 hv).trans_lt h
 unfold tag at he
 unfold Soft.Twist.p at hu₂ hv₂ he
 ext k
 fin_cases k
 · exact hu₀.trans hv₀.symm
 · exact hu₁.trans hv₁.symm
 · change u 2=v 2
   omega
 · change u 3=v 3
   omega
theorem slice_coeff(h:degreeOf 2 H<p)(hd:d∈sliceSupport H i j):
  (slice H i j).coeff (tag d)=H.coeff d:=by
 rw[slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
 intro u hu hne
 exact Polynomial.coeff_monomial_of_ne _ (fun he=>hne (tag_inj h hd hu he).symm)
theorem slice_ne(h:degreeOf 2 H<p)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have hc:=slice_coeff (i:=d 0) (j:=d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact(mem_support_iff.mp hd) hc.symm
theorem slice_zero_bound(h:degreeOf 2 H<p)(hd:d∈H.support)
  (hv:∀z∈Γ,(slice H (d 0) (d 1)).eval (seed z)=0):
  Γ.card≤ seedDegree H:=
 (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (slice_ne h hd)
  seed_injective.injOn hv).trans (slice_degree ..)
def jetIndex(d:Fin 4 →₀ ℕ):=(d 0,d 1)
theorem eval_slices(S:Finset (ℕ×ℕ))(hs:∀d∈H.support,jetIndex d∈S)
  (u v:XField)(z:K):
  eval ![u,v,seed z,seed (σ z)] H =
   ∑k∈S,u^k.1*v^k.2*(slice H k.1 k.2).eval (seed z):=by
 rw[eval_eq',←sum_fiberwise_of_maps_to hs]
 refine sum_congr rfl fun k _=> ?_
 rw[slice,Polynomial.eval_finsetSum,mul_sum]
 have he:(H.support.filter fun d=>jetIndex d=k)=sliceSupport H k.1 k.2:=by
  cases k
  ext d
  simp only[mem_filter,sliceSupport,jetIndex,Prod.mk.injEq]
 rw[he]
 refine sum_congr rfl fun d hd=> ?_
 obtain⟨_,hd₀,hd₁⟩:=mem_filter.mp hd
 rw[Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
 change H.coeff d*(u^k.1*v^k.2*seed z^d 2*seed (σ z)^d 3)=_
 rw[seed_frob,tag,pow_add,pow_mul]
 ac_rfl
theorem eval_linear_slices(hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)
  (g:Decoders)(z:K):
  eval (point g z) H =
   physical (g z)*(slice H 1 0).eval (seed z)+(slice H 0 0).eval (seed z):=by
 have hs:∀d∈H.support,jetIndex d∈({(1,0),(0,0)}:Finset (ℕ×ℕ)):=by
  intro d hd
  have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
  simp only[jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
 rw[point,eval_slices _ hs]
 simp
theorem Input.linear_law(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  (hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)(hm:degreeOf 2 H<p)
  (he:1≤ seedDegree H)(hh:Counts g Γ H):
  Γ.card<7*seedDegree H:=by
 refine h.linear_value hΓ he (slice_degree H 1 0) (slice_degree H 0 0) ?_ ?_
 · obtain⟨d,hd⟩:=support_nonempty.mpr hn
   have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
   have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
   have hc:=slice_ne hm hd
   rw[show d 1=0 by omega] at hc
   rcases show d 0=1∨d 0=0 by omega with h₀|h₀
   · exact .inl (h₀ ▸ hc)
   · exact .inr (h₀ ▸ hc)
 · intro z hz
   rw[←eval_linear_slices hu hv]
   exact hh z hz
end
end
end Quartz71
end
/- QuartzValue -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def toBase:Law →+* Poly4:=MvPolynomial.map baseFieldEquivRatFunc.symm.toRingHom
def scalarPoint(g:Decoders)(z:K):Fin 4→XField:= ![physical (g z),0,0,seed z]
theorem toBase_support(H:Law):(toBase H).support=H.support:=
 support_map_of_injective _ baseFieldEquivRatFunc.symm.toRingHom.injective
theorem toBase_ne{H:Law}(h:H≠0):toBase H≠0:=by
 rw[←support_nonempty,toBase_support]
 exact support_nonempty.mpr h
theorem toBase_degree(H:Law)(i:Fin 4):degreeOf i (toBase H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point(g:Decoders)(z:K):
  baseFieldEquivRatFunc.symm.toRingHom ∘ scalarPoint g z=point4 value g z:=by
 funext i
 apply baseFieldEquivRatFunc.injective
 change baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm _)=_
 rw[AlgEquiv.apply_symm_apply]
 fin_cases i
 · exact(baseFieldEquivRatFunc_algebraMap _).symm
 · exact(map_zero baseFieldEquivRatFunc).symm
 · exact(map_zero baseFieldEquivRatFunc).symm
 · change seed z=baseFieldEquivRatFunc
    (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)))
   rw[baseFieldEquivRatFunc_algebraMap,RatFunc.algebraMap_C]
   rfl
theorem toBase_eval(h:Input r g t B V F a w)(H:Law)(z:K)
  (hv:eval (scalarPoint g z) H=0):
  eval (selectedJet value _ (fromInput h) z) (toBase H)=0:=by
 rw[fromInput_jet,←toBase_point,toBase,←map_eval,hv,map_zero]
end Curve
open Quartz71.Curve
variable{H:Law}{d e l R:ℕ}
theorem Input.scalar_cost(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hp0:1≤l)
  (hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*lamMode1 178363 (131071+(B.natDegree-a)) (l,0,0,0)<129*p7000)
  (hk:Kcost1 178363 (131071+(B.natDegree-a)) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (scalarPoint g z) H=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have ht:(model r (B.natDegree-a)).overhead≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 have h₁':=(toBase_degree H 1).trans h₁
 have h₂':=(toBase_degree H 2).trans h₂
 have hd':=(toBase_degree H 0).le.trans hd
 have he':=(toBase_degree H 3).le.trans he
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 exact value_plane _ (fromInput h) (by simp[model]) ht hΓ (toBase_ne hp)
  h₁' h₂' hd' he' hp0 hl hdp (by rw[hm];exact heps) (by rw[hm];exact hk)
  (fun z hz=>toBase_eval h H z (hv z hz))
theorem Input.scalar_small(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hlo:2≤d)(hhi:d≤448)
  (hv:∀z∈Γ,eval (scalarPoint g z) H=0):
  10000*Γ.card≤10000*d+10000*e+89000*(d-1)*e:=by
 have hb:=h.upper
 obtain⟨heps,hk⟩:=value_cost (d:=d-1) (k:=131071+(B.natDegree-a))
  (by omega) (by omega)
 exact h.scalar_cost hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
  heps hk hv
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCompress -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
abbrev Exp4:=Fin 4 →₀ ℕ
def reindex(H:Law)(S:Finset Exp4)(f:Exp4→Exp4):Law:=
 ∑d∈S,monomial (f d) (H.coeff d)
variable{H:Law}{S:Finset Exp4}{f:Exp4→Exp4}{d:Exp4}{i:Fin 4}{k:ℕ}
theorem reindex_coeff(hf:Set.InjOn f S)(hd:d∈S):
  (reindex H S f).coeff (f d)=H.coeff d:=by
 rw[reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
 intro u hu hne
 rw[coeff_monomial,ite_eq_right (fun he=>hne (hf hu hd he))]
theorem reindex_ne(hf:Set.InjOn f S)(hd:d∈S)(hh:d∈H.support):
  reindex H S f≠0:=by
 have hc:=reindex_coeff (H:=H) hf hd
 intro hz
 simp only[hz,AddMonoidAlgebra.coeff_zero] at hc
 exact(mem_support_iff.mp hh) hc.symm
theorem reindex_degree(hc:∀d∈S,f d i≤k):degreeOf i (reindex H S f)≤k:=by
 rw[degreeOf_eq_sup]
 apply Finset.sup_le_iff.mpr
 intro u hu
 unfold reindex at hu
 obtain⟨d,hd,he⟩:=mem_biUnion.mp (support_sum hu)
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton] at he
   exact he ▸ hc d hd
theorem reindex_eval(H:Law)(S:Finset Exp4)(f:Exp4→Exp4)(P:Fin 4→XField):
  eval P (reindex H S f) =
   ∑d∈S,H.coeff d*(P 0^f d 0*P 1^f d 1*P 2^f d 2*P 3^f d 3):=by
 rw[reindex,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
def packExp(d:Exp4):Exp4:=
 Finsupp.single 0 (d 0)+Finsupp.single 1 (d 1)+Finsupp.single 3 (tag d)
@[simp] theorem packExp0 (d:Exp4):packExp d 0=d 0:=by simp[packExp]
@[simp] theorem packExp1 (d:Exp4):packExp d 1=d 1:=by simp[packExp]
@[simp] theorem packExp2 (d:Exp4):packExp d 2=0:=by simp[packExp]
@[simp] theorem packExp3 (d:Exp4):packExp d 3=tag d:=by simp[packExp]
def pack(H:Law):Law:=reindex H H.support packExp
theorem pack_ne(hm:degreeOf 2 H<p)(hn:H≠0):pack H≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 refine reindex_ne ?_ hd hd
 intro u hu v hv he
 have hs (j:Fin 4):=DFunLike.congr_fun he j
 have h₀:=hs 0
 have h₁:=hs 1
 have h₃:=hs 3
 simp only[packExp0,packExp1,packExp3] at h₀ h₁ h₃
 exact tag_inj (i:=v 0) (j:=v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
  (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem pack_degree0(H:Law):degreeOf 0 (pack H)≤degreeOf 0 H:=by
 refine reindex_degree fun d hd=> ?_
 rw[packExp0]
 exact le_degreeOf_of_mem_support 0 hd
theorem pack_degree1(H:Law):degreeOf 1 (pack H)≤degreeOf 1 H:=by
 refine reindex_degree fun d hd=> ?_
 rw[packExp1]
 exact le_degreeOf_of_mem_support 1 hd
theorem pack_degree2(H:Law):degreeOf 2 (pack H)=0:=by
 exact Nat.eq_zero_of_le_zero (reindex_degree fun d _=>(packExp2 d).le)
theorem pack_degree3(H:Law):degreeOf 3 (pack H)≤ seedDegree H:=by
 refine reindex_degree fun d hd=> ?_
 rw[packExp3]
 exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
  (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem pack_eval(H:Law)(u v:XField)(z:K):
  eval ![u,v,0,seed z] (pack H)=eval ![u,v,seed z,seed (σ z)] H:=by
 rw[pack,reindex_eval,eval_eq' _ H]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one]
 change H.coeff d*(u^d 0*v^d 1*seed z^tag d) =
  H.coeff d*(u^d 0*v^d 1*seed z^d 2*seed (σ z)^d 3)
 rw[seed_frob,tag,pow_add,pow_mul,mul_assoc (u^d 0*v^d 1)]
theorem pack_scalar(hv:degreeOf 1 H=0)(g:Decoders)(z:K):
  eval (Curve.scalarPoint g z) (pack H)=eval (point g z) H:=by
 rw[Curve.scalarPoint,pack_eval,eval_eq',eval_eq']
 refine sum_congr rfl fun d hd=> ?_
 have h:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 rw[Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
 rfl
theorem Input.value_small(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  {D E:ℕ}(hd:degreeOf 0 H≤D)(hv:degreeOf 1 H=0)
  (hm:degreeOf 2 H<p)(he:seedDegree H≤E)(hlo:2≤D)(hhi:D≤448)
  (hh:Counts g Γ H):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=by
 refine h.scalar_small hΓ (pack_ne hm hn)
  (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
  ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) hlo hhi ?_
 intro z hz
 rw[pack_scalar hv]
 exact hh z hz
end
/- QuartzTwist -/
section
variable{H:Law}{d:Fin 4 →₀ ℕ}{z:K}
theorem jet_index(hd:d∈H.support):d 0+d 1≤jetDegree H:=by
 have h:Finsupp.weight ![1,1,0,0] d≤jetDegree H:=Finset.le_sup hd
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
 simpa using h
def atom(H:Law)(i j:ℕ)(z:K):XField:=(slice H i j).eval (seed z)
theorem atom_sum(H:Law)(i j:ℕ)(z:K):
  atom H i j z= ∑d∈sliceSupport H i j,H.coeff d *
   (seed z^d 2*seed (σ z)^d 3):=by
 simp only[atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
  pow_mul,seed_frob]
end
end Quartz71
end
end
