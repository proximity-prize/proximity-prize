import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.Localization.FractionRing

set_option linter.all false
set_option Elab.async false

section UnitRevisedCompressedBasis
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
namespace Koala7014.ShiftedBasis.RevisedCompression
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

end Koala7014.ShiftedBasis.RevisedCompression
end
end UnitRevisedCompressedBasis

section UnitRevisedOverlapBasis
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
namespace Koala7014.ShiftedBasis.RevisedCompression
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

theorem energy_insert (hx : x ∉ s) (h : (A x).card = 178315) :
    energy A (insert x s) = 178315+2*load A s x+energy A s := by
  unfold energy load
  rw [sum_insert hx,sum_insert hx]
  have hs : shared A x x = 178315 := by simp [shared,h]
  simp_rw [sum_insert hx]
  rw [sum_add_distrib,hs]
  have hsym : ∑ y ∈ s, shared A y x = ∑ y ∈ s, shared A x y :=
    sum_congr rfl fun y _ => shared_comm A y x
  rw [hsym]
  ring

theorem energy_lower (h : ∀ i ∈ s, (A i).card = 178315) :
    s.card*(s.card*121293) ≤ energy A s := by
  let f (i : α) (j : Fin 262144) := if j ∈ A i then (1:ℕ) else 0
  let g (j : Fin 262144) := ∑ i ∈ s, f i j
  have ha : ∑ j, g j = s.card*178315 := by
    unfold g
    rw [sum_comm]
    have he (i) (hi : i ∈ s) : ∑ j, f i j = 178315 := by simp [f,h i hi]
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
theorem balanced_family (A : α → Bucket) (h : ∀ i ∈ Γ, (A i).card = 178315)
    (hs : m+1 ≤ Γ.card) :
    ∃ s ⊆ Γ, s.card = m+1 ∧ ∀ z ∈ Γ, z ∉ s →
      s.card*121293 ≤ (if 1000 ≤ m then 57081 else 83829) + load A s z := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (energy A) (powersetCard_nonempty.mpr hs)
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  refine ⟨s,hsub,hc,fun z hz hzs => ?_⟩
  have hle (i) (hi : i ∈ s) : load A s i + shared A z i ≤ 178315 + load A s z := by
    have hn : z ∉ s.erase i := fun e => hzs (mem_of_mem_erase e)
    have h₀ := hmin (insert z (s.erase i)) (mem_powersetCard.mpr
      ⟨insert_subset hz ((erase_subset i s).trans hsub),by
        rw [card_insert_of_notMem hn,card_erase_of_mem hi,hc]; omega⟩)
    have h₁ := energy_insert (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
    rw [insert_erase hi] at h₁
    rw [h₁,energy_insert hn (h z hz)] at h₀
    have e (x) : load A (s.erase i) x + shared A x i = load A s x :=
      sum_erase_add _ _ hi
    have e' : shared A i i = 178315 := by simp [shared,h i (hsub hi)]
    have := e i
    have := e z
    omega
  have he := energy_lower (s:=s) (A:=A) fun i hi => h i (hsub hi)
  have ht := sum_le_card_nsmul s _ _ hle
  rw [sum_add_distrib,smul_eq_mul] at ht
  change energy A s + load A s z ≤ _ at ht
  split
  · rename_i hsize
    have hb := (Nat.add_le_add_right he (load A s z)).trans ht
    rw [hc] at hb ⊢
    by_contra! hsmall
    have hm := Nat.mul_le_mul_left m hsmall.le
    nlinarith only [hm,hb,hsize]
  have hshare (i) (hi : i ∈ s) : 94486 ≤ shared A z i := by
    unfold shared
    have he := Finset.card_union_add_card_inter (A z) (A i)
    have hd := Finset.card_le_univ (A z ∪ A i)
    rw [Fintype.card_fin] at hd
    rw [h z hz,h i (hsub hi)] at he
    omega
  have ht' := he.trans (sum_le_card_nsmul s _ (83829 + load A s z)
    (fun i hi => by have := hle i hi; have := hshare i hi; omega))
  rw [smul_eq_mul] at ht'
  exact le_of_mul_le_mul_left ht' (by omega)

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
  have hd : (X^i : Polynomial F).degree < (s.card : WithBot ℕ) := by
    rw [degree_X_pow,hc]
    exact_mod_cast (show i<m+1 by omega)
  let φ : Polynomial F →ₐ[F] U := Polynomial.aeval Y
  have hv' : (Y:U)^i = φ (X^i) := by simp [φ]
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

theorem clear_common {D W : L[X]} (hd : D ≠ 0) (hw : W ≠ 0) (h : D.natDegree = 178315)
    (hh : (m+1)*121293 ≤ (if 1000 ≤ m then 57081 else 83829) + W.natDegree) :
    ∃ g : L[X], ∀ p : L[X], W ∣ D*p → p.natDegree ≤ m*k →
      ∃ q, p = g*q ∧ q.natDegree ≤ (k-121293)*m + (if 1000 ≤ m then 114103 else 140851) := by
  let c := GCDMonoid.gcd W D
  obtain ⟨g,hg⟩ : c ∣ W := gcd_dvd_left W D
  have hn : c ≠ 0 := left_ne_zero_of_mul (hg ▸ hw)
  have hn' : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hw)
  have hcg : W.natDegree = c.natDegree + g.natDegree := by rw [hg,natDegree_mul hn hn']
  have hc : c.natDegree ≤ 178315 := (natDegree_le_of_dvd (gcd_dvd_right W D) hd).trans h.le
  refine ⟨g,fun p hp he => ?_⟩
  have hq : W ∣ c*p := dvd_gcd_mul_iff_dvd_mul.mpr hp
  rw [hg] at hq
  obtain ⟨q,hq⟩ := (mul_dvd_mul_iff_left hn).mp hq
  refine ⟨q,hq,?_⟩
  by_cases hq' : q=0
  · simp [hq']
  rw [hq,natDegree_mul hn' hq'] at he
  have hr : m*k ≤ (k-121293)*m + 121293*m := by
    rw [←add_mul,mul_comm m]
    exact Nat.mul_le_mul_right m (by omega)
  split_ifs at * <;> omega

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

theorem shared_factor (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k)
    (hs : s ⊆ Γ) (hc : s.card = m+1) {i : α} (hi : i ∈ Γ)
    (hu : s.card*121293 ≤ (if 1000 ≤ m then 57081 else 83829) + load A s i) (z : F) :
    ∃ g : L[X], ∀ j ∈ s, ∃ q : L[X],
      jet (v i) z (cardPoly (fun i => ι (v i)) s j) = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*m+(if 1000 ≤ m then 114103 else 140851) := by
  let D := subVanishPoly node (A i)
  let f (j : α) := subVanishPoly node (A i ∩ A j)
  let W := ∏ j ∈ s, f j
  have hf (j : α) (_ : j ∈ s) : f j ≠ 0 := subVanishPoly_ne_zero _ _
  have dw : W.natDegree = load A s i := by
    unfold W
    rw [natDegree_prod s f hf]
    simp only [f,subVanishPoly_natDegree,load,shared]
  have dd : D.natDegree = 178315 := by simp only [D,subVanishPoly_natDegree,hA i hi]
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
theorem balanced_powers (m : ℕ) (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) = Submodule.span F (powers L m)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*m+(if 1000 ≤ m then 114103 else 140851) := by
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
    (hn : Function.Injective node) (hA : ∀ i ∈ Γ, 178315 ≤ (A i).card)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*(d-t)+(if 1000 ≤ d-t then 114103 else 140851)+k*t := by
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

end Koala7014.ShiftedBasis.RevisedCompression
end
end UnitRevisedOverlapBasis
