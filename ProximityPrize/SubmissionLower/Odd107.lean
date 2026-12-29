import ProximityPrize.SubmissionLower.OddBudget107
import ProximityPrize.SubmissionLower.OddGuards107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem singleOfCut (hi : Raw.index H = 6) (hu : ord x=6)
    (hm : ∀ y∈H.support, ord y=6 → y.degree≤r+x.degree)
    (hn : cut x H ≠ 0) (d : ℕ) :
    ∃ P : Polynomial (Polynomial k), Odd.lift P = cut x H ∧ P ≠ 0 ∧ P.natDegree≤r ∧
      Odd.height d P + d*x.degree ≤ altitude d H := by
  have hs (y : Shape) (hy : y∈(cut x H).support) : y=Finsupp.single 0 (y 0) ∧ y.degree≤r := by
    unfold cut at hy
    have hv := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
    rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
        + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at hv
    have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=ord) hv).trans hi.le
    have he : ord (y+x)=6 ∧ y 1=0 ∧ y 2=0 ∧ y 3=0 := by
      rw [ord_eq] at hu hl ⊢
      simp only [Finsupp.add_apply] at hl ⊢
      omega
    have hd := hm _ hv he.1
    rw [map_add Finsupp.degree] at hd
    refine ⟨?_,by omega⟩
    ext i
    fin_cases i <;> simp [he.2.1,he.2.2.1,he.2.2.2]
  obtain ⟨P,hp⟩ := Odd.from_single (G:=cut x H) (fun y hy => (hs y hy).1)
  have hp' : P≠0 := by intro he;exact hn (hp.symm.trans (by simp [he,Odd.lift]))
  have hy (i : ℕ) (hc : P.coeff i ≠ 0) : Finsupp.single 0 i ∈ (cut x H).support := by
    rwa [MvPolynomial.mem_support_iff,←hp,Odd.lift_coeff]
  refine ⟨P,hp,hp',?_,?_⟩
  · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
  have hv : Odd.height d P ≤ altitude d (cut x H) := by
    refine Odd.height_upper hp' fun i hc => ?_
    have hx := Raw.ceiling d _ _ (hy i hc)
    rwa [←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
  rw [Nat.mul_comm d]
  exact (Nat.add_le_add_right hv _).trans (cut_cost hn d)

theorem atTube (α β : k) :
    eval (0:Fin 4 → Polynomial k) (tube α β (xx 0)) = Polynomial.C β := by
  simp [tube_X,lead]

theorem mapCut {P : Polynomial (Polynomial k)} (hp : Odd.lift P=F) (hj : j≤10)
    (h : lineX α^m ∣ tube α β (iter 0 j F)) :
    (Polynomial.X-Polynomial.C α)^m ∣ (Polynomial.taylor (Polynomial.C β) P).coeff j := by
  rw [←hp] at h
  exact Odd.lift_divides (atTube α β) hj h

def axis22 (a b c : ℕ) : Shape := Finsupp.equivFunOnFinite.symm ![0,a,b,c]

theorem axisOrd (a b c : ℕ) : ord (axis22 a b c) = a+2*b+3*c := by
  rw [ord_eq] <;> rfl

theorem axisDegree (a b c : ℕ) : (axis22 a b c).degree = a+b+c := by
  rw [deg_eq]
  change 0+a+b+c = a+b+c
  rw [Nat.zero_add]

theorem axisCut (a b c : ℕ) (H : Form k) :
    cut (axis22 a b c) H = iter 1 a (iter 2 b (iter 3 c H)) := by
  have h0 : axis22 a b c 0 = 0 := rfl
  have h1 : axis22 a b c 1 = a := rfl
  have h2 : axis22 a b c 2 = b := rfl
  have h3 : axis22 a b c 3 = c := rfl
  rw [cut,h0,iter_zero,h1,h2,h3]

theorem axisNil (n : ℕ) : iter 0 n (0 : Form k) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_zero]

theorem tight22 (hi : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hs : topSlope H≤16 ∨ H.totalDegree≤12) (hb : H.totalDegree≤13)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (ho : summit H%2=1) : summit H≤11 := by
  have h₁ : summit H ≤ 12 := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h₃ : x 3≤1 := by
      rw [←Clipped.tag_eq]
      exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
    have hd : x.degree≤13 := (le_totalDegree hx).trans hb
    have hn := cut_ne hx (by omega)
    rcases hs with hs|hs
    swap
    · exact (le_totalDegree hx).trans hs
    have hl := (Finset.le_sup (f:=Finsupp.weight slope) hx).trans hs
    rw [slope_eq] at hl
    by_contra! hu
    rw [ord_eq] at he
    rw [deg_eq] at hu hl
    have hs : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨ (x 1=1 ∧ x 2=1 ∧ x 3=1) := by omega
    apply hn
    unfold cut
    rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw [a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
      rw [h222]
      exact axisNil _
    rw [a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0
    rw [h123]
    exact axisNil _
  omega

section QuadContact
theorem three22 (hu : Raw.index H=6) (hpair : Bevel.topPair H=3)
    (hb : H.totalDegree≤13) : pd 2 (pd 2 (pd 2 H))≠0 := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  have hp : Finsupp.weight DoubleCut.tag x=3 := he.symm.trans hpair
  rw [DoubleCut.tag_eq] at hp
  have hq : ord x≤6 := (Finset.le_sup (f:=ord) hx).trans hu.le
  have hv := cut_ne hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
  rw [ord_eq] at hq
  unfold cut at hv
  rw [show x 3=0 by omega,show x 2=3 by omega,show x 1=0 by omega] at hv
  intro hz
  apply hv
  change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
  rw [hz]
  exact axisNil _

variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem quadBase (hi : Raw.index H≤6) (h : z^m ∣ T H) :
    z^(m-3) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  apply cancel_line (m:=m) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
      pd 2 (pd 2 (pd 2 (T H))) - 3*z*pd 1 (pd 2 (pd 2 (T H))) +
      3*z^2*pd 1 (pd 1 (pd 2 (T H))) - z^3*pd 1 (pd 1 (pd 1 (T H))) := by
    simp only [jet1,jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,lineEight_die223 hi,gone (i:=2) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide)),gone (i:=3) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_sub (dvd_add (dvd_sub (partial_local 2 (partial_local 2 (partial_local 2 h))) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h))) _)

theorem quadGuard (hi : Raw.index H≤6)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(Aster71.Odd.due3 m j) ∣ T (iter 0 j (pd 2 (pd 2 (pd 2 H)))) := by
  have hbase := quadBase α β hi h
  have hidx : Raw.index (pd 2 (pd 2 (pd 2 H)))≤0 :=
    index_lo 2 (index_lo 2 (index_lo 2 hi))
  unfold Aster71.Odd.due3
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 0) (plus5_222 α β hi h)) (plus3_222 α β hi h)) (plus1_222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 1) (plus6_0222 α β hi h)) (plus4_0222 α β hi h)) (plus2_0222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 2) (qforce7_00222 α β hi h)) (plus5_00222 α β hi h)) (plus3_00222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (qforce10_000222 α β hi h) (qforce8_000222 α β hi h)) (plus6_000222 α β hi h)) (plus4_000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (qforce9_0000222 α β hi h) (qforce7_0000222 α β hi h)) (plus5_0000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (qforce10_00000222 α β hi h) (qforce8_00000222 α β hi h)) (plus6_00000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (qforce9_000000222 α β hi h) (qforce7_000000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (qforce10_0000000222 α β hi h) (qforce8_0000000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (qforce9_00000000222 α β hi h)
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (qforce10_000000000222 α β hi h)
    exact (pow_dvd_pow _ (by omega)).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

end QuadContact

theorem drop22 (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h1113 : pd 1 (pd 1 (pd 1 (pd 3 H)))=0) (h1122 : pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤11) (he : x.degree%2=1)
    (hne : cut x H ≠ 0) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  by_cases hs : x.degree≤5
  · exact low10 hp hu ht x hx h₃ hs he i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he hs ⊢
  unfold cut at hne ⊢
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by
    have hx₂ : x 2 ≤ 3 := by omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0; rw [h222]; exact axisNil _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0; rw [h123]; exact axisNil _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 2 (pd 2 H)))) = 0; rw [h1122]; exact axisNil _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 3 H)))) = 0; rw [h1113]; exact axisNil _))
  · rw [a,b,c] at hn he hs ⊢
    have hv : x 0=2 ∨ x 0=4 ∨ x 0=6 := by omega
    rcases hv with hv|hv|hv <;> rw [hv]
    · exact plus10_0011112 _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact plus10_000011112 _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact plus10_00000011112 _ _ hu.le hz h222 h123 h1113 h1122 hh
  · rw [a,b,c] at hn he hs ⊢
    have hv : x 0=1 ∨ x 0=3 ∨ x 0=5 := by omega
    rcases hv with hv|hv|hv <;> rw [hv]
    · exact plus10_0111111 _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact plus10_000111111 _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact plus10_00000111111 _ _ hu.le hz h222 h123 h1113 h1122 hh

theorem small22 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hd : 131071≤d)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h1113 : pd 1 (pd 1 (pd 1 (pd 3 H)))=0) (h1122 : pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
    (v : Shape) (hq : ord v=6) (hv : v∈H.support) (hl : v.degree≤11) (hpv : v.degree%2=1)
    (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree) :
    1831168 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := cut_ne hv (by omega)
  have hcost := cut_cost hn d
  have hs := cut_flat hq hmax hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (15-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop22 hp hu ht h222 h123 h1113 h1122 v hq ht' hl hpv hn i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem Trace.oddSamples (τ : Trace ρ fam D S) :
    Odd.Samples (grid ρ) (word ρ fam) (131071+D.natDegree) 178324 := by
  refine ⟨IRSProfile.card_index,?_,?_⟩
  · intro U V hv
    obtain ⟨z,hz,y,hy,hzy⟩ := fam.pair
    have hex : ∃ a∈fam.labels, U+V*((fam.g a).map ρ) ≠ 0 := by
      by_contra! he
      have hp := add_left_cancel ((he z hz).trans (he y hy).symm)
      exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
    obtain ⟨a,ha,hne⟩ := hex
    obtain ⟨J,hJ,hits⟩ := chosen ρ fam ha
    exact ⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,hits,hne⟩
  intro P m hn hd
  exact roots_bound (J:=univ) (μ:=m) (grid_inj ρ) hn (fun i _ => hd i)

private theorem widen3 {n l p q a b : ℕ}
    (h : 1831168 ≤ n+(l+p)+22*((131071+b)-(131071+a))) :
    1831168 ≤ n+(l+max p (13081+q))+22*(b-a) := by
  rw [Nat.add_sub_add_left] at h
  omega

private theorem widen4 {n l p q a b : ℕ}
    (h : 1818087 ≤ n+(l+q)+22*((131071+b)-(131071+a))) :
    1831168 ≤ n+(l+max p (13081+q))+22*(b-a) := by
  rw [Nat.add_sub_add_left] at h
  omega

private theorem widenSmall {n l p q a b : ℕ}
    (h : 1831168 ≤ n+l) :
    1831168 ≤ n+(l+max p (13081+q))+22*(b-a) := by omega

theorem Trace.quadNineteen (τ : Trace ρ fam D S) (hu : Raw.index H=6)
    (hpair : Bevel.topPair H=3) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hD : D.natDegree≤1007) :
    let level22 : ℕ := altitude (131071+D.natDegree) H
    2916044 ≤ (∑ i,(10-μ i)) + (level22+(632*level22+999)/1000) + 22*(1007-D.natDegree) := by
  intro level22
  have hx : ord (axis22 0 3 0)=6 := by rw [axisOrd] <;> decide
  have hl : (axis22 0 3 0).degree=3 := by rw [axisDegree] <;> decide
  have hn : cut (axis22 0 3 0) H ≠ 0 := by
    rw [axisCut]
    exact three22 hu hpair hb
  have hmax (y : Shape) (hy : y∈H.support) (_ : ord y=6) :
      y.degree≤10+(axis22 0 3 0).degree := by
    rw [hl]
    exact (le_totalDegree hy).trans hb
  obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw [hl] at hm
  have hv (i : I) (j : ℕ) (hj : j≤10) :
      lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut (axis22 0 3 0) H)) := by
    rw [axisCut]
    exact quadGuard _ _ hu.le (hp i).divides j hj
  have hh := Odd.barrier τ.oddSamples (by omega) Odd.rate3Paid hn' hr Odd.cover3
    (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
  change 233203302400 + 163200*((131071+D.natDegree)*(10+3)) ≤ 221753244480 +
    163200*(altitude (131071+D.natDegree) H) + 100000*∑ i,(10-μ i) at hh
  dsimp [level22]
  omega

theorem Trace.oddTwentyTwo (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=1) (hs : topSlope H≤16 ∨ H.totalDegree≤12) (hD : D.natDegree≤1007) :
    let level22 : ℕ := altitude (131071+D.natDegree) H
    let delta22 : ℕ := level22-13*(131071+1007)
    1831168 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
      22*(1007-D.natDegree) := by
  intro level22 delta22
  have hz := two_zero ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1831168 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
        22*(1007-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.collect3 τ.oddSamples (by omega) hn' hr
      (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact widen3 (b:=1007) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤7+x.degree)
      (hv : ∀ i j, j≤7 → lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1831168 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
        22*(1007-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.collect4 τ.oddSamples (by omega) hn' hr
      (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact widen4 (b:=1007) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (axis22 0 3 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h222
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact guard222 _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (axis22 1 1 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h123
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact guard123 _ _ hu.le hz (hp i).divides j hj
  have hh₀ := tight22 hu ht hs hb h222 h123 ho
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (axis22 3 0 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1113
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact guard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (axis22 2 2 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1122
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact guard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hc := small22 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    h222 h123 h1113 h1122 v hq hv (by omega) ho hm
  exact widenSmall (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
end Aster71.Swell
end
