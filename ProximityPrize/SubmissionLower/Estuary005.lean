-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary004

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- SlabFees71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Finset Filtration
def sizeRow (q : ℕ) := fastCard U 3 q 3300 * (1070814000-131072*q)
end Koala73.Slab71
end

/- SlabSource71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Finset Filtration
theorem sizeRowAt510 : sumNat sizeRow 510 = 2901860965944428544 := by
  decide +kernel
theorem sizeRowAt1020 : sumNat sizeRow 1020 = 43732274391699997488 := by
  exact Sharp71.combine sizeRow 510 510 1020 2901860965944428544 40830413425755568944 43732274391699997488 (by decide) sizeRowAt510 (by decide +kernel) (by decide)
theorem sizeRowAt1530 : sumNat sizeRow 1530 = 203034678511979181408 := by
  exact Sharp71.combine sizeRow 1020 510 1530 43732274391699997488 159302404120279183920 203034678511979181408 (by decide) sizeRowAt1020 (by decide +kernel) (by decide)
theorem sizeRowAt2040 : sumNat sizeRow 2040 = 501982201496587931488 := by
  exact Sharp71.combine sizeRow 1530 510 2040 203034678511979181408 298947522984608750080 501982201496587931488 (by decide) sizeRowAt1530 (by decide +kernel) (by decide)
theorem sizeRowAt2550 : sumNat sizeRow 2550 = 859343826203096261600 := by
  exact Sharp71.combine sizeRow 2040 510 2550 501982201496587931488 357361624706508330112 859343826203096261600 (by decide) sizeRowAt2040 (by decide +kernel) (by decide)
theorem sizeRowAt3060 : sumNat sizeRow 3060 = 1213770890594724489312 := by
  exact Sharp71.combine sizeRow 2550 510 3060 859343826203096261600 354427064391628227712 1213770890594724489312 (by decide) sizeRowAt2550 (by decide +kernel) (by decide)
theorem sizeRowAt3570 : sumNat sizeRow 3570 = 1538739048473764676320 := by
  exact Sharp71.combine sizeRow 3060 510 3570 1213770890594724489312 324968157879040187008 1538739048473764676320 (by decide) sizeRowAt3060 (by decide +kernel) (by decide)
theorem sizeRowAt4080 : sumNat sizeRow 4080 = 1829614055139711299680 := by
  exact Sharp71.combine sizeRow 3570 510 4080 1538739048473764676320 290875006665946623360 1829614055139711299680 (by decide) sizeRowAt3570 (by decide +kernel) (by decide)
theorem sizeRowAt4590 : sumNat sizeRow 4590 = 2086348507975244815840 := by
  exact Sharp71.combine sizeRow 4080 510 4590 1829614055139711299680 256734452835533516160 2086348507975244815840 (by decide) sizeRowAt4080 (by decide +kernel) (by decide)
theorem sizeRowAt5100 : sumNat sizeRow 5100 = 2308942406980365224800 := by
  exact Sharp71.combine sizeRow 4590 510 5100 2086348507975244815840 222593899005120408960 2308942406980365224800 (by decide) sizeRowAt4590 (by decide +kernel) (by decide)
theorem sizeRowAt5610 : sumNat sizeRow 5610 = 2497395752155072526560 := by
  exact Sharp71.combine sizeRow 5100 510 5610 2308942406980365224800 188453345174707301760 2497395752155072526560 (by decide) sizeRowAt5100 (by decide +kernel) (by decide)
theorem sizeRowAt6120 : sumNat sizeRow 6120 = 2651708543499366721120 := by
  exact Sharp71.combine sizeRow 5610 510 6120 2497395752155072526560 154312791344294194560 2651708543499366721120 (by decide) sizeRowAt5610 (by decide +kernel) (by decide)
theorem sizeRowAt6630 : sumNat sizeRow 6630 = 2771880781013247808480 := by
  exact Sharp71.combine sizeRow 6120 510 6630 2651708543499366721120 120172237513881087360 2771880781013247808480 (by decide) sizeRowAt6120 (by decide +kernel) (by decide)
theorem sizeRowAt7140 : sumNat sizeRow 7140 = 2857912464696715788640 := by
  exact Sharp71.combine sizeRow 6630 510 7140 2771880781013247808480 86031683683467980160 2857912464696715788640 (by decide) sizeRowAt6630 (by decide +kernel) (by decide)
theorem sizeRowAt7650 : sumNat sizeRow 7650 = 2909803594549770661600 := by
  exact Sharp71.combine sizeRow 7140 510 7650 2857912464696715788640 51891129853054872960 2909803594549770661600 (by decide) sizeRowAt7140 (by decide +kernel) (by decide)
theorem sizeRowAt8083 : sumNat sizeRow 8083 = 2927062340438697546784 := by
  exact Sharp71.combine sizeRow 7650 433 8083 2909803594549770661600 17258745888926885184 2927062340438697546784 (by decide) sizeRowAt7650 (by decide +kernel) (by decide)
end Koala73.Slab71
end

/- SlabCheck71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Finset Filtration
theorem valid : TableOK U 3 3301 := tableOK_of_check (by decide +kernel)
theorem passes : trails U V 3 3301 = true := by decide +kernel
end Koala73.Slab71
end

/- SlabLayers71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Finset Filtration
theorem mass : srcCost 3 3300 8082 1 0 = 6579786808758 := by
  rw [←scan_correct valid passes (by decide)]
  decide +kernel
end Koala73.Slab71
end

/- SlabTotals71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Finset Filtration
theorem size : srcCost 3 3300 8082 1070814000 131072 = 2927062340438697546784 := by
  rw [← fastSource_eq valid (by decide)]
  exact sizeRowAt8083
end Koala73.Slab71
end

/- SlabLinear71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slab71
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
private theorem entry (E N i d : ℕ) (hd : d ≤ N) (hi : N*i ≤ E) :
    (E - d*i) * N = (E - N*i) * d + (1-0*i) * (E * (N - d)) := by
  have ht := (Nat.mul_le_mul_right i hd).trans hi
  rw [zero_mul,Nat.sub_zero,one_mul]
  zify [ht,hi,hd]
  ring
private theorem total (E N d : ℕ) (hd : d ≤ N) (f : ℕ → ℕ) (t : Finset ℕ)
    (ht : ∀ i ∈ t, N*i ≤ E) :
    (∑ i ∈ t, f i * (E-d*i)) * N =
    (∑ i ∈ t, f i * (E-N*i)) * d +
    (∑ i ∈ t, f i * (1-0*i)) * (E*(N-d)) := by
  rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_assoc,mul_assoc,mul_assoc,←mul_add]
  exact congrArg (f i * ·) (entry E N i d hd (ht i hi))
private theorem reduced {d x y z : ℕ} (hd : d ≤ 131072)
    (h : x * 131072 = y * d + z * (1070814000 * (131072 - d)))
    (hy : y = 2927062340438697546784) (hz : z = 6579786808758) :
    x = 2927062340438697546784 + 31422923976094753 * (131072 - d) := by
  rw [hy,hz] at h
  omega
theorem linear (d : ℕ) (hd : d ≤ 131072) :
    srcCost 3 3300 8082 1070814000 d =
      2927062340438697546784 + 31422923976094753 * (131072 - d) :=
  reduced hd (total 1070814000 131072 d hd (fun i => (slice 3 i 3300).card)
    (range (8082+1)) (fun i hi => by have := mem_range.mp hi; omega)) size mass
end Koala73.Slab71
end
end

/- SlabBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slab71
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S : Set (Fin (3+1) → F)} {h p : Form F 3}
variable {k : ℕ}
def Block (k : ℕ) (S : Set (Fin (3+1) → F)) (h : Form F 3) : Prop :=
  h ≠ 0 ∧ ∀ (j : ℕ), j < 2130706433 → ∀ p : Form F 3, cap 3300 8082 p →
    (∀ z ∈ S, p ∈ thick z (j+1)) → h^(j+1-k) ∣ p
theorem Block.first (hk : k ≤ 155) (hh : Block k S h) : common S 3300 8082 (k+1) h := by
  intro p hp hv
  have he := hh.2 k (by omega) p hp hv
  rwa [show k+1-k=1 by omega,pow_one] at he
theorem Block.degree (hk : k ≤ 155) (hh : Block k S h) (hp : p≠0) (hc : cap 3300 8082 p)
    (hv : ∀ z ∈ S, p ∈ thick z (k+1)) : h.totalDegree ≤ 8082 :=
  (totalDegree_le_of_dvd_of_isDomain (hh.first hk _ hc hv) hp).trans (degree_le hc.1)
variable [CharP F 2130706433]
theorem maximal (hk : k ≤ 155) (hp : p≠0) (hc : cap 3300 8082 p) (hv : ∀ z ∈ S, p ∈ thick z (k+1)) :
    ∃ h, Block k S h ∧ ∀ v, Prime v → common S 3300 8082 (k+1) v → v ∣ h := by
  let P : ℕ → Prop := fun n => ∃ h, Block k S h ∧ h.totalDegree=n
  have h0 : P 0 := by
    refine ⟨1,⟨one_ne_zero,?_⟩,totalDegree_one⟩
    intro j hj q hq hx
    rw [one_pow]; exact one_dvd _
  obtain ⟨h,hh,he⟩ := Nat.findGreatest_spec (by decide : 0 ≤ 8082) h0
  refine ⟨h,hh,?_⟩
  intro v hprime hvv
  by_contra hn
  have hrel : IsRelPrime v h := by
    refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hprime.ne_zero).mpr ?_
    intro d hd hd' hdpr
    exact hn ((hdpr.irreducible.associated_of_dvd hprime.irreducible hd).dvd_iff_dvd_left.mp hd')
  have hsmall := (totalDegree_le_of_dvd_of_isDomain (hvv _ hc hv) hp).trans (degree_le hc.1)
  obtain ⟨i,hi⟩ := prime_var hprime
  have hpi := active_partial (by omega : v.totalDegree < 2130706433) hi
  have hu : Block k S (v*h) := by
    refine ⟨mul_ne_zero hprime.ne_zero hh.1,?_⟩
    intro j hj q hq hx
    rw [mul_pow]
    exact hrel.pow.mul_dvd (buffered hq hprime hpi hvv hj hx) (hh.2 j hj q hq hx)
  have hl : Nat.findGreatest P 8082 < (v*h).totalDegree := by
    rw [totalDegree_mul_of_isDomain hprime.ne_zero hh.1,←he]
    have := prime_degree hprime
    omega
  exact Nat.findGreatest_is_greatest hl (hu.degree hk hp hc hv) ⟨_,hu,rfl⟩
variable [Infinite F] {ι : Type*} [Fintype ι] {x : ι ↪ F} {y : ι → F} {a : F} {d : ℕ}
variable (hn : Fintype.card ι = 262144) (ha : ∀ i, x i ≠ a)
  (hz : realized x y a d 178469 S) (hd : d ≤ 131072) (hk : k ≤ 155)
attribute [local irreducible] srcCost layers
theorem sum_vol (w q k M : ℕ) :
    ∑ j ∈ range (k+M), Filtration.volume 3 3300 8082 w q (j+1-k) =
    k * srcCost 3 3300 8082 1 0 + ∑ j ∈ range M, Filtration.volume 3 3300 8082 w q (j+1) := by
  rw [sum_range_add]
  congr 1
  · rw [sum_congr rfl (g:=fun _ => srcCost 3 3300 8082 1 0) (fun j hj => by
      have h := mem_range.mp hj
      rw [show j+1-k=0 by omega]
      simp [Filtration.volume]),sum_const,card_range,smul_eq_mul]
  apply sum_congr rfl
  intro j hj
  rw [show k+j+1-k=j+1 by omega]
end Koala73.Slab71
end
end

/- SlabRange71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slab71
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
private theorem beyond (E N i d : ℕ) (hd : N ≤ d) (hi : N*i ≤ E) :
    (E-N*i) * d ≤ (E-d*i) * N + (1-0*i) * (E*(d-N)) := by
  rw [zero_mul,Nat.sub_zero,one_mul]
  have ht := Nat.mul_le_mul_right N (by omega : E ≤ (E-d*i)+d*i)
  zify [hi,hd] at ht ⊢
  linarith only [ht]
private theorem extend (E N d : ℕ) (hd : N ≤ d) (f : ℕ → ℕ) (t : Finset ℕ)
    (ht : ∀ i ∈ t, N*i ≤ E) :
    (∑ i ∈ t, f i * (E-N*i)) * d ≤
    (∑ i ∈ t, f i * (E-d*i)) * N +
    (∑ i ∈ t, f i * (1-0*i)) * (E*(d-N)) := by
  rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc,mul_assoc,mul_assoc,←mul_add]
  exact Nat.mul_le_mul_left _ (beyond E N i d hd (ht i hi))
private theorem reduce_high {d x y z : ℕ} (hd : 131072 ≤ d)
    (h : y*d ≤ x*131072 + z*(1070814000*(d-131072)))
    (hy : y = 2927062340438697546784) (hz : z = 6579786808758) :
    2927062340438697546784 ≤ x + 31422923976094753 * (d-131072) := by
  rw [hy,hz] at h
  omega
theorem above (d : ℕ) (hd : 131072 ≤ d) :
    2927062340438697546784 ≤
      srcCost 3 3300 8082 1070814000 d + 31422923976094753 * (d-131072) :=
  reduce_high hd (extend 1070814000 131072 d hd (fun i => (slice 3 i 3300).card)
    (range (8082+1)) (fun i hi => by have := mem_range.mp hi; omega)) size mass
variable {F : Type} [Field F] [Infinite F] {ι : Type} [Fintype ι] {d j : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F} {S : Set (Fin (3+1) → F)}

end Koala73.Slab71
end
end

/- UpperSelect71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a : ℕ}
variable {h : Form Generic 3}
namespace UpperSelect71
abbrev J := Fin (3+1)
def expense (c b f j : ℕ) := if 4≤j then f else if 3≤j then c else b
variable {c b f k : ℕ}
theorem pos (hc : f ≤ c) (hf : 0 < f) (hb : 0 < b) (j : ℕ) : 0 < expense c b f j := by
  unfold expense;split_ifs <;> omega
theorem choose (hc : f ≤ c) (hf : 0 < f) (hb : 0 < b)
    (T : Finset (J → Generic)) (hn : b*b*c*f < T.card) :
    ∃ P : Ideal Forms, Nonempty (Concentrated (expense c b f (dim P)) T P) := by
  let p : ℕ → ℚ := fun i => allowance (expense c b f) i
  have hpos (i : ℕ) : 0 < p i := by
    unfold p
    exact_mod_cast allowance_pos _ (pos hc hf hb) i
  have hs : p (Nat.card J) < (T.card : ℚ) := by
    rw [show Nat.card J = 4 by simp [J]]
    unfold p
    exact_mod_cast (show allowance (expense c b f) 4 < T.card by simpa [allowance,expense] using hn)
  obtain ⟨P,hcl⟩ := select_profile (b:=p) (T:=T) (by simp [p,allowance]) hpos hs
  refine ⟨P,⟨p,hpos,?_,hcl⟩⟩
  change (allowance (expense c b f) (dim P - 1) : ℚ) * expense c b f (dim P) ≤ allowance (expense c b f) (dim P)
  suffices hh : allowance (expense c b f) (dim P - 1) * expense c b f (dim P) =
      allowance (expense c b f) (dim P) by exact_mod_cast hh.le
  conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
end UpperSelect71
end Koala73.Slices.Orbit
end
end

/- PivotCount71 -/
section
set_option autoImplicit false
namespace Koala73.Pivot71
open Finset
def gap (W b c d : ℕ) : ℕ :=
  let s := W-(b+2*c+3*d)
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def count (W m a b c d : ℕ) : ℕ :=
  m-(a+min (3*a) (gap W b c d))
def bill (W m : ℕ) : ℕ :=
  ∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1),
    if b+2*c+3*d ≤ W then ∑ a ∈ range m, count W m a b c d else 0
end Koala73.Pivot71
end

/- PivotUnit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
structure Jet (R : Type*) where
  t : R
  u : R
  v : R
  w : R
  z : R
namespace Jet
variable (J : Jet R)
def raw (h a b c d : ℕ) : R := J.t^h * J.u^a * J.v^b * J.w^c * J.z^d
def L := J.u-J.t*J.v
def M := J.L + J.t^2*J.w
def N := J.M - J.t^3*J.z
structure Hit (J : Jet R) : Prop where
  first : J.t ∣ J.u
  next : J.t^2 ∣ J.L
  third : J.t^3 ∣ J.M
  fourth : J.t^4 ∣ J.N
inductive Window (l r e : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c) : Window l r e (J.raw h a b c d)
  | zero : Window l r e 0
  | add {x y : R} : Window l r e x → Window l r e y → Window l r e (x+y)
  | sub {x y : R} : Window l r e x → Window l r e y → Window l r e (x-y)
theorem raw_mul (h a b c d k e f g l : ℕ) :
    J.raw h a b c d * J.raw k e f g l = J.raw (h+k) (a+e) (b+f) (c+g) (d+l) := by
  simp only [raw,pow_add]
  ring
variable {J} {l r e l' r' e' : ℕ} {x y : R}
theorem Window.mul (hx : J.Window l r e x) (hy : J.Window l' r' e' y) :
    J.Window (l+l') (r+r') (e+e') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega)
theorem Window.expand (hx : J.Window l r e x) (hr : r ≤ r') (he : e' ≤ e) :
    J.Window l r' e' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h))
def Cert (J : Jet R) (a b c s k : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.Window (b+2*c) (b+2*c+s) (c+1) (x-J.raw 0 a b c 0)
theorem Cert.mul {p q v w f : ℕ} (hu : J.Cert a b c s k) (hv : J.Cert p q v w f) :
    J.Cert (a+p) (b+q) (c+v) (s+w) (k+f) := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.Window (b+2*c) (b+2*c+s) c (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega)
  have hq : J.Window (q+2*v) (q+2*v+w) v y := by
    have ht : J.Window (q+2*v) (q+2*v+w) v (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _)).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
  exact h₃
theorem Cert.spare (hu : J.Cert a b c s k) (hs : s ≤ i) : J.Cert a b c i k := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl⟩
end Jet
end Koala73.Pivot71
end
end

/- PivotSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.one (hp : J.Hit) : J.Cert 1 0 0 1 1 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))
theorem Hit.two (hp : J.Hit) : J.Cert 1 0 0 2 2 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide))
theorem Hit.three (hp : J.Hit) : J.Cert 1 0 0 3 3 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide))
theorem Hit.cross (hp : J.Hit) : J.Cert 1 1 0 1 2 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide))
theorem Hit.tall (hp : J.Hit) : J.Cert 1 1 0 2 3 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide))
theorem Hit.high (hp : J.Hit) : J.Cert 1 0 1 2 3 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide))
theorem Hit.cubic (hp : J.Hit) : J.Cert 1 2 0 1 3 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide))
end Jet
end Koala73.Pivot71
end
end

/- PivotPack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.plain (hp : J.Hit) (a b c s : ℕ) : J.Cert a b c s 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp.first _) _) _
theorem Cert.join {p q v w x y z i j : ℕ}
    (h₁ : J.Cert 1 p q v w) (h₂ : J.Cert a b c s k)
    (hb : b+p=x) (hc : c+q=y) (hs : s+v ≤ z) (hk : k+w=i) (ha : a+1=j) :
    J.Cert j x y z i := by
  subst x y i j
  exact (h₂.mul h₁).spare hs
theorem Hit.pack (hp : J.Hit) (ha : k ≤ 3*a) (hs : k ≤ 3*s)
    (hb : k ≤ s+b+c) (hc : 4*k ≤ 6*s+3*b) : J.Cert a b c s k := by
  induction a generalizing b c s k with
  | zero =>
    rw [show k=0 by omega]
    exact hp.plain _ _ _ _
  | succ a ih =>
    by_cases h : k < 3
    · interval_cases k
      · exact hp.plain _ _ _ _
      · exact hp.one.join (hp.plain a b c 0) rfl rfl (by omega) rfl rfl
      · by_cases h₂ : 2 ≤ s
        · exact hp.two.join (hp.plain a b c 0) rfl rfl h₂ rfl rfl
        exact hp.cross.join (hp.plain a (b-1) c 0) (by omega) rfl (by omega) rfl rfl
    by_cases h₂ : 2 ≤ b
    · exact hp.cubic.join (ih (b:=b-2) (c:=c) (k:=k-3) (s:=s-1)
        (by omega) (by omega) (by omega) (by omega))
        (by omega) rfl (by omega) (by omega) rfl
    by_cases h₁ : 1 ≤ c
    · exact hp.high.join (ih (b:=b) (c:=c-1) (k:=k-3) (s:=s-2)
        (by omega) (by omega) (by omega) (by omega))
        rfl (by omega) (by omega) (by omega) rfl
    by_cases h₀ : 1 ≤ b
    · exact hp.tall.join (ih (b:=b-1) (c:=c) (k:=k-3) (s:=s-2)
        (by omega) (by omega) (by omega) (by omega))
        (by omega) rfl (by omega) (by omega) rfl
    exact hp.three.join (ih (b:=b) (c:=c) (k:=k-3) (s:=s-3)
      (by omega) (by omega) (by omega) (by omega))
      rfl rfl (by omega) (by omega) rfl
end Jet
end Koala73.Pivot71
end
end

/- PivotExchange71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R} {F : Type*} [Field F] [Algebra F R]
variable (S : Submodule F R)
theorem Window.mem {l r e : ℕ} {x : R} (hx : J.Window l r e x)
    (hs : ∀ h a b c d, l ≤ b+2*c+3*d → b+2*c+3*d ≤ r →
      (l = b+2*c+3*d → e ≤ c) → J.raw h a b c d ∈ S) : x ∈ S := by
  induction hx with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | sub _ _ hx hy => exact S.sub_mem hx hy
  | base h a b c d h₁ h₂ h₃ => exact hs h a b c d h₁ h₂ h₃
theorem Hit.exchange (hp : J.Hit) (hw : b+2*c+3*d ≤ W)
    (hh : count W m a b c d ≤ h)
    (hz : ∀ r, J.t^m ∣ r → r ∈ S)
    (hs : ∀ h' a' b' c' d', b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ W →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') → J.raw h' a' b' c' d' ∈ S) :
    J.raw h a b c d ∈ S := by
  let k := min (3*a) (gap W b c d)
  let s := W-(b+2*c+3*d)
  have hk : k ≤ 3*a ∧ k ≤ 3*s ∧ k ≤ s+b+c ∧ 4*k ≤ 6*s+3*b := by
    simp only [k,gap,s]
    omega
  obtain ⟨x,hx,he⟩ := hp.pack hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  have ht : J.Window (3*d) (3*d) 0 (J.raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega)
  have hm := he.mul ht
  rw [sub_mul,raw_mul,zero_add,zero_add] at hm
  have hd : x*J.raw h 0 0 0 d ∈ S := by
    apply hz
    have hu : m ≤ a+k+h := by
      unfold count at hh
      unfold k
      omega
    refine (pow_dvd_pow _ hu).trans ?_
    rw [pow_add,raw]
    exact mul_dvd_mul hx (by simp)
  have hn := hm.mem S (fun _ _ _ _ _ h₁ h₂ h₃ => hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃)
  simpa only [sub_sub_cancel,Nat.add_zero] using S.sub_mem hd hn
theorem Hit.reduce (hp : J.Hit)
    (hz : ∀ r, J.t^m ∣ r → r ∈ S)
    (hs : ∀ h a b c d, b+2*c+3*d ≤ W → h < count W m a b c d → J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ W) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ W → W-(b+2*c+3*d) < i → W-c < j →
      J.raw h a b c d ∈ S from this (W+1) (W+1) _ _ _ _ _ hw (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃
      by_cases hh : h < count W m a b c d
      · exact hs _ _ _ _ _ h₁ hh
      apply hp.exchange S h₁ (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₄ h₅ h₆
      by_cases h₇ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₅ (by omega) (by omega)
      exact ih (W+1) _ _ _ _ _ h₅ (by omega) (by omega)
end Jet
end Koala73.Pivot71
end
end

/- PivotPull71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
def shift (e : OutExp 3) : OutExp 3 :=
  e + Finsupp.single (localT 3) (3*e (localE 3))
theorem shift_inj : Function.Injective shift := by
  intro e f he
  have ha := congrArg (fun a : OutExp 3 => a (localE 3)) he
  simp [shift, localE, localT, localAux] at ha
  unfold shift at he
  rw [show e (localE 3) = f (localE 3) from ha] at he
  exact add_right_cancel he
theorem shift_monomial (e : OutExp 3) (x : F) :
    normalizeError 3 (monomial e x) = monomial (shift e) x := by
  conv_rhs => rw [shift,show x=x*1 by simp,← monomial_mul_monomial,← X_pow_eq_monomial]
  rw [monomial_eq,e.prod_fintype _ (fun _ => pow_zero _)]
  simp only [Fintype.prod_option,map_mul,algHom_C,map_pow,map_prod]
  change C x * (normalizeError 3 (MvPolynomial.X (localT 3)) ^ e (localT 3) *
    (normalizeError 3 (MvPolynomial.X (localE 3)) ^ e (localE 3) *
      ∏ j : Fin 3, normalizeError 3 (MvPolynomial.X (localY j)) ^ e (localY j))) =
    C x * (MvPolynomial.X (localT 3) ^ e (localT 3) * (MvPolynomial.X (localE 3) ^ e (localE 3) *
      ∏ j : Fin 3, MvPolynomial.X (localY j) ^ e (localY j))) * MvPolynomial.X (localT 3) ^ (3*e (localE 3))
  simp only [normalizeError_T,normalizeError_E,normalizeError_Y,mul_pow,pow_mul]
  ring
def pull (F : Type*) [Field F] (m : ℕ) :
    LocalPolynomial F 3 →ₗ[F] (LowContactIndex 3 m → F) :=
  LinearMap.pi fun e => lcoeff F (shift e.val)
theorem pull_normalize (Q : LocalPolynomial F 3) (m : ℕ) :
    pull F m (normalizeError 3 Q) = lowContactCoefficients m Q := by
  classical
  rw [as_sum Q,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [shift_monomial]
  ext i
  change (monomial (shift e) (Q.coeff e)).coeff (shift i.val) = (monomial e (Q.coeff e)).coeff i.val
  simp only [coeff_monomial,shift_inj.eq_iff]
theorem pull_eq (x y : F) (P : DifferentialPolynomial F 3) (m : ℕ) :
    pull F m (normalizedLocalSubstitution 3 x y P) = localConstraintCoordinatesAt m x y P := by
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled,AlgHom.comp_apply,pull_normalize]
  rfl
theorem pull_kill {P : LocalPolynomial F 3} (h : MvPolynomial.X (localT 3) ^ m ∣ P) :
    pull F m P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  ext i
  change (MvPolynomial.X (localT 3)^m*Q).coeff (shift i.val) = 0
  rw [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
  intro he
  have hz := Finsupp.single_le_iff.mp he
  have ht := i.property
  rw [localContactOrder_eq] at ht
  simp [shift] at hz
  omega
end Koala73.Pivot71
end
end

/- PivotHit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
def here (F : Type*) [Field F] : Jet (LocalPolynomial F 3) :=
  ⟨MvPolynomial.X (localT 3),localCorrection 3 + MvPolynomial.X (localT 3) ^ 4 * MvPolynomial.X (localE 3),
   MvPolynomial.X (localY (0 : Fin 3)),MvPolynomial.X (localY (1 : Fin 3)),MvPolynomial.X (localY (2 : Fin 3))⟩
theorem here_hit (F : Type*) [Field F] : (here F).Hit := by
  have hu : (here F).u = (here F).t * (here F).v - (here F).t^2 * (here F).w +
      (here F).t^3 * (here F).z + (here F).t^4 * MvPolynomial.X (localE 3) := by
    simp [here,localCorrection,Fin.sum_univ_succ]
    ring
  constructor
  · refine ⟨(here F).v-(here F).t*(here F).w+(here F).t^2*(here F).z+
      (here F).t^3*MvPolynomial.X (localE 3),?_⟩
    rw [hu];ring
  · refine ⟨-(here F).w+(here F).t*(here F).z+(here F).t^2*MvPolynomial.X (localE 3),?_⟩
    rw [Jet.L,hu];ring
  · refine ⟨(here F).z+(here F).t*MvPolynomial.X (localE 3),?_⟩
    rw [Jet.M,Jet.L,hu];ring
  · refine ⟨MvPolynomial.X (localE 3),?_⟩
    rw [Jet.N,Jet.M,Jet.L,hu];ring
theorem weight_eq (e : InExp 3) : fullDerivativeJetWeight e =
    e (some 1)+2*e (some 2)+3*e (some 3) := by
  rw [← weight_in]
  simp [wt,inJet,Fin.sum_univ_succ]
  omega
theorem normalized (e : InExp 3) (c : F) :
    normalizedLocalSubstitution 3 0 0 (monomial e c) =
      c • (here F).raw (e none) (e (some 0)) (e (some 1)) (e (some 2)) (e (some 3)) := by
  rw [monomial_eq,e.prod_fintype _ (fun _ => pow_zero _)]
  simp only [Fintype.prod_option,Fin.prod_univ_succ,
    map_mul,algHom_C,map_pow,normalizedLocalSubstitution_X,normalizedLocalSubstitution_Y_zero,
    map_zero,zero_add,normalizedLocalSubstitution_Y_succ,Algebra.smul_def,algebraMap_eq,Jet.raw]
  simp [here,mul_assoc]
end Koala73.Pivot71
end
end

/- PivotRows71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Classical
variable {F : Type*} [Field F]
abbrev Row := Σ _d : ℕ, Σ _c : ℕ, Σ _b : ℕ, Σ _a : ℕ, ℕ
def keys (W m : ℕ) : Finset Row :=
  (range (W+1)).sigma fun d => (range (W+1)).sigma fun c =>
    (range (W+1)).sigma fun b => if b+2*c+3*d ≤ W then
      (range m).sigma fun a => range (count W m a b c d) else ∅
theorem card_keys (W m : ℕ) : (keys W m).card = bill W m := by
  simp [keys,bill,card_sigma,apply_ite Finset.card]
theorem key (hw : b+2*c+3*d ≤ W) (hh : h < count W m a b c d) :
    (⟨d,c,b,a,h⟩ : Row) ∈ keys W m := by
  simp only [keys,mem_sigma,mem_range,ite_eq_left hw]
  unfold count at *
  omega
def rowValue (F : Type*) [Field F] (m : ℕ) (i : Row) : LowContactIndex 3 m → F :=
  pull F m ((here F).raw i.2.2.2.2 i.2.2.2.1 i.2.2.1 i.2.1 i.1)
def hull (F : Type*) [Field F] (W m : ℕ) :=
  Submodule.span F (Set.range (fun i : ↥(keys W m) => rowValue F m i.val))
instance (F : Type*) [Field F] (W m : ℕ) : Module.Finite F (hull F W m) :=
  Module.Finite.span_of_finite F (Set.finite_range _)
theorem reach (hw : b+2*c+3*d ≤ W) :
    pull F m ((here F).raw h a b c d) ∈ hull F W m := by
  let S := (hull F W m).comap (pull F m)
  change (here F).raw h a b c d ∈ S
  refine (here_hit F).reduce (m:=m) S ?_ ?_ hw
  · intro r hr
    change pull F m r ∈ hull F W m
    rw [pull_kill hr]
    exact Submodule.zero_mem _
  intro h a b c d hw hh
  exact Submodule.subset_span (s:=Set.range (fun i : ↥(keys W m) => rowValue F m i.val))
    ⟨⟨_,key hw hh⟩,rfl⟩
end Koala73.Pivot71
end
end

/- PivotRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m B W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F] {ι κ : Type*} [Fintype κ]
theorem at_zero (Q : DifferentialPolynomial F 3)
    (hw : ∀ u ∈ Q.support, fullDerivativeJetWeight u ≤ W) :
    localConstraintCoordinatesAt m 0 0 Q ∈ hull F W m := by
  rw [←pull_eq,as_sum Q,map_sum,map_sum]
  apply Submodule.sum_mem
  intro e he
  rw [normalized,map_smul]
  apply Submodule.smul_mem
  apply reach
  rw [← weight_eq]
  exact hw _ he
theorem translate (x y : F) (Q : DifferentialPolynomial F 3) :
    localConstraintCoordinatesAt m x y Q =
      localConstraintCoordinatesAt m 0 0 (globalPointTranslation x y Q) := by
  have hc (a b : F) (P : DifferentialPolynomial F 3) :
      localConstraintCoordinatesAt m a b P =
      lowContactCoefficients m (localConstraintAt m a b P) := by
    ext r
    change (unscaledLocalSubstitution 3 a b P).coeff r.val =
      (projectLowContact m (unscaledLocalSubstitution 3 a b P)).coeff r.val
    simp [coeff_projectLowContact,r.property]
  rw [hc,localConstraintAt_eq_zero_globalPointTranslation,hc]
open Filtration
variable {x : ι ↪ F} {y : ι → F} {a : F} {g D : ℕ}
end Koala73.Pivot71
end
end

/- PivotFeeClosed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Koala73.Pivot71.Fee
open Finset
def ramp (t : ℕ) : ℕ := (t*t+3*t+4)/6
def wedge (t : ℕ) : ℕ := (2*t^3+15*t^2+30*t+25)/72
theorem ramp_step (t : ℕ) : ramp (t+3) = ramp t + (t+3) := by
  unfold ramp
  ring_nf
  omega
theorem wedge_step (t : ℕ) : wedge (t+2) = wedge t + ramp (t+2) := by
  obtain ⟨n,i,hi,rfl⟩ : ∃ n i, i < 6 ∧ t = 6*n+i :=
    ⟨t/6,t%6,by omega, by omega⟩
  interval_cases i <;> unfold wedge ramp <;> ring_nf <;> omega
theorem ramp_sum (N t : ℕ) (ht : t ≤ N) :
    ∑ d ∈ range N, (t - 3*d) = ramp t := by
  induction N generalizing t with
  | zero => simp [show t = 0 by omega, ramp]
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    by_cases he : 3 ≤ t
    · obtain ⟨q,rfl⟩ : ∃ q, t = q+3 := ⟨t-3, by omega⟩
      rw [ramp_step, ← ih q (by omega)]
      congr 1
      exact sum_congr rfl fun i _ => by omega
    · have hz : ∑ d ∈ range N, (t - 3*(d+1)) = 0 :=
        sum_eq_zero fun d _ => by omega
      rw [hz, zero_add]
      interval_cases t <;> decide
theorem ramp_wedge (N t : ℕ) (ht : t ≤ N) :
    ∑ c ∈ range N, ramp (t - 2*c) = wedge t := by
  induction N generalizing t with
  | zero => simp [show t = 0 by omega, wedge]
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    by_cases he : 2 ≤ t
    · obtain ⟨q,rfl⟩ : ∃ q, t = q+2 := ⟨t-2, by omega⟩
      rw [wedge_step, ← ih q (by omega)]
      congr 1
      exact sum_congr rfl fun i _ => congrArg ramp (by omega)
    · have hz : ∑ c ∈ range N, ramp (t - 2*(c+1)) = 0 := by
        apply sum_eq_zero
        intro c _
        rw [show t - 2*(c+1) = 0 by omega]
        rfl
      rw [hz, zero_add]
      interval_cases t <;> decide
theorem wedge_sum (N t : ℕ) (ht : t ≤ N) :
    ∑ d ∈ range N, ∑ c ∈ range N, (t - 2*c - 3*d) = wedge t := by
  rw [sum_comm, ← ramp_wedge N t ht]
  exact sum_congr rfl fun _ _ => ramp_sum _ _ (by omega)
end Koala73.Pivot71.Fee
end

/- PivotFeeNumber71 -/
section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
namespace Koala73.Pivot71.Fee
open Finset
def levels (W h : ℕ) : ℕ :=
  let y := W-h
  let r := (2*h)/3
  (r+1) * ramp (y+1) + wedge (y-(r+1)/2) + wedge (y-(r+2)/2) - wedge y
def payout (m h : ℕ) : ℕ := if h = 0 then 0 else m+1-h-(h+2)/3
def net (h : ℕ) := levels 3300 h * payout 6000 h
def partialSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => partialSum n a + net (a+n)
theorem net_prefix (n a : ℕ) :
    ∑ h ∈ range (a+n), net h = (∑ h ∈ range a, net h) + partialSum n a := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [← Nat.add_assoc, sum_range_succ, ih, partialSum, Nat.add_assoc]
theorem gross : ∑ h ∈ range 3301, net h = 7057673542357460 := by
  change ∑ h ∈ range (0+3301), net h = _
  rw [net_prefix, sum_range_zero, zero_add]
  decide +kernel
theorem initial : levels 3300 0 = 1001429276 := by decide +kernel
end Koala73.Pivot71.Fee
end

/- PivotFeeRow71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Koala73.Pivot71.Fee
open Finset
def admitted (W h b c d : ℕ) : ℕ :=
  if b+2*c+3*d ≤ W ∧ h ≤ gap W b c d then 1 else 0
def extent (y r c d : ℕ) : ℕ :=
  if c < y+1-3*d then min (y+r+1-2*c-3*d) (2*y+r+1-4*c-6*d) else 0
theorem restrict_range {«Y» N : ℕ} (hy : «Y» ≤ N) (f : ℕ → ℕ)
    (hf : ∀ a, «Y» ≤ a → f a = 0) :
    ∑ i ∈ range N, f i = ∑ i ∈ range «Y», f i := by
  symm
  apply sum_subset (range_mono hy)
  exact fun a _ ha => hf a (Nat.le_of_not_lt (mt mem_range.mpr ha))
theorem tally {n m : ℕ} (h : n ≤ m) :
    ∑ i ∈ range m, (if i < n then 1 else (0 : ℕ)) = n := by
  rw [restrict_range h _ (by intro i hi; simp only [ite_eq_right (Nat.not_lt_of_ge hi)])]
  calc
    _ = ∑ _i ∈ range n, (1 : ℕ) := sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)
    _ = n := by simp
theorem admitted_sum (W h c d : ℕ) (hh : h ≤ W) :
    ∑ b ∈ range (W+1), admitted W h b c d = extent (W-h) (2*h/3) c d := by
  have hw : extent (W-h) (2*h/3) c d ≤ W+1 := by
    unfold extent
    split <;> omega
  rw [← tally hw]
  refine sum_congr rfl ?_
  intro b _
  apply if_congr _ rfl rfl
  unfold gap extent
  dsimp only
  split <;> omega
theorem extent_identity (y r c d «Y» : ℕ) (hy : «Y» = y+1-3*d) (hc : c < «Y») :
    extent y r c d + (y - 2*(«Y»-1-c) - 3*d) + c*2 =
      (r+«Y») + (y-(r+1)/2 - 2*(«Y»-1-c) - 3*d) + (y-(r+2)/2 - 2*(«Y»-1-c) - 3*d) := by
  unfold extent
  rw [ite_eq_left (by omega)]
  omega
theorem extent_row (y r d «Y» : ℕ) (hy : «Y» = y+1-3*d) :
    (∑ c ∈ range «Y», extent y r c d) + (∑ c ∈ range «Y», (y - 2*c - 3*d)) =
      (r+1)*«Y» + (∑ c ∈ range «Y», (y-(r+1)/2 - 2*c - 3*d)) +
      (∑ c ∈ range «Y», (y-(r+2)/2 - 2*c - 3*d)) := by
  have hs := sum_congr (s₁:=range «Y») rfl (fun c hc =>
    extent_identity y r c d «Y» hy (mem_range.mp hc))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_range_reflect (fun c => y-2*c-3*d),
    sum_range_reflect (fun c => y-(r+1)/2-2*c-3*d),
    sum_range_reflect (fun c => y-(r+2)/2-2*c-3*d),
    ← sum_mul, sum_range_id_mul_two, sum_const, card_range, Nat.nsmul_eq_mul] at hs
  have he : «Y»*(r+«Y») = (r+1)*«Y» + «Y»*(«Y»-1) := by
    cases «Y» with
    | zero => simp
    | succ «Y» => rw [Nat.add_sub_cancel]; ring
  omega
theorem wide_row (W h d : ℕ) (hh : h ≤ W) :
    let y := W-h
    let r := 2*h/3
    (∑ c ∈ range (W+1), ∑ b ∈ range (W+1), admitted W h b c d) +
      (∑ c ∈ range (W+1), (y - 2*c - 3*d)) =
      (r+1)*(y+1-3*d) + (∑ c ∈ range (W+1), (y-(r+1)/2 - 2*c - 3*d)) +
      (∑ c ∈ range (W+1), (y-(r+2)/2 - 2*c - 3*d)) := by
  dsimp only
  simp_rw [admitted_sum W h _ d hh]
  have hy : W-h+1-3*d ≤ W+1 := by omega
  rw [restrict_range hy _ (by intro i hi; exact ite_eq_right (Nat.not_lt_of_ge hi)),
      restrict_range hy _ (by intro i hi; omega),
      restrict_range hy _ (by intro i hi; omega),
      restrict_range hy _ (by intro i hi; omega)]
  exact extent_row _ _ _ _ rfl
theorem layers (W h : ℕ) (hh : h ≤ W) :
    (∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1), admitted W h b c d)
      = levels W h := by
  have hs := sum_congr (s₁:=range (W+1)) rfl (fun d _ => wide_row W h d hh)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ramp_sum (W+1) _ (by omega), wedge_sum (W+1) _ (by omega),
    wedge_sum (W+1) _ (by omega), wedge_sum (W+1) _ (by omega)] at hs
  unfold levels
  dsimp only
  omega
end Koala73.Pivot71.Fee
end

/- PivotFeeAge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Koala73.Pivot71.Fee
open Finset
def charged (m g : ℕ) : ℕ := ∑ a ∈ range m, (m-(a+min (3*a) g))
theorem charged_base (m : ℕ) : charged m 0 = m*(m+1)/2 := by
  have ht : charged m 0 + (∑ a ∈ range m, a) = m*m := by
    unfold charged
    rw [← sum_add_distrib]
    calc
      _ = ∑ _a ∈ range m, m := by
        refine sum_congr rfl ?_
        intro a ha
        have := mem_range.mp ha
        omega
      _ = m*m := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
  have hx := sum_range_id_mul_two m
  have hy : m*(m+1) + m*(m-1) = 2*(m*m) := by
    cases m with
    | zero => rfl
    | succ m => rw [Nat.add_sub_cancel]; ring
  omega
theorem charged_step (m h : ℕ) (hh : 4*(h+1) ≤ 3*m) :
    charged m (h+1) + payout m (h+1) = charged m h := by
  have hx : charged m h + ((h+3)/3) = charged m (h+1) + (m-h) := by
    unfold charged
    rw [← tally (m:=m) (show (h+3)/3 ≤ m by omega), ← tally (m:=m) (Nat.sub_le m h),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    split_ifs <;> omega
  unfold payout
  rw [ite_eq_right (by omega)]
  omega
theorem amortize (m g : ℕ) (hg : 4*g ≤ 3*m) :
    charged m g + (∑ h ∈ range (g+1), payout m h) = m*(m+1)/2 := by
  induction g with
  | zero => simp [payout, charged_base]
  | succ g ih =>
    rw [sum_range_succ, add_comm _ (payout m (g+1)), ← add_assoc, charged_step m g hg]
    exact ih (by omega)
theorem parcel (W m b c d : ℕ) (hw : 4*W ≤ 3*m) :
    (if b+2*c+3*d ≤ W then ∑ a ∈ range m, count W m a b c d else 0) +
      (∑ h ∈ range (W+1), admitted W h b c d * payout m h) =
      admitted W 0 b c d * (m*(m+1)/2) := by
  by_cases ha : b+2*c+3*d ≤ W
  · have hg : gap W b c d ≤ W := by unfold gap; dsimp only; omega
    rw [ite_eq_left ha, restrict_range (Nat.succ_le_succ hg) _ (by
      intro h hh
      simp [admitted, show ¬ h ≤ gap W b c d by omega])]
    have he : (∑ h ∈ range (gap W b c d + 1), admitted W h b c d * payout m h) =
        ∑ h ∈ range (gap W b c d + 1), payout m h := by
      refine sum_congr rfl ?_
      intro h hh
      simp [admitted, ha, Nat.lt_succ_iff.mp (mem_range.mp hh)]
    rw [he, show admitted W 0 b c d = 1 by simp [admitted, ha], one_mul]
    exact amortize m _ (by omega)
  · simp [ha, admitted]
theorem total (W m : ℕ) (hw : 4*W ≤ 3*m) :
    bill W m + (∑ h ∈ range (W+1), levels W h * payout m h) =
      levels W 0 * (m*(m+1)/2) := by
  have he : (∑ h ∈ range (W+1), levels W h * payout m h) =
      ∑ h ∈ range (W+1), ∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1),
        admitted W h b c d * payout m h := by
    refine sum_congr rfl ?_
    intro h hh
    rw [← layers W h (Nat.lt_succ_iff.mp (mem_range.mp hh))]
    simp_rw [sum_mul]
  unfold bill
  rw [he, ← layers W 0 (Nat.zero_le _), sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro c _
  rw [sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun b _ => parcel W m b c d hw)
end Koala73.Pivot71.Fee
end
