import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.SlopeLinear
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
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


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Aster71.Bevel

theorem slope_seven (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+4 ≤ topSlope H)
    (hl : 7≤b) (hr : b≤13) (hm : b≤m+3) (d : ℕ) (hd : d≤262144) :
    262144 + d*(b-1) ≤ (∑ i,(m-μ i)) + altitude d H := by
  by_cases hb8 : 8≤b
  · exact slope_four hi hc hp hb hu hs hb8 hr hm d hd
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  have hdeg : b-1 ≤ x.degree := by omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
end Triple
end Aster71.Contact
end
end TripleFour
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


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.spill_seven {χ L₀ L₁ y : ℕ} (τ : Trace ρ fam D S)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 7≤H.totalDegree)
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=L₁ ∨ y≤L₀-L₁)
    (hlin : Raw.index H=6 → H.totalDegree≤11 → Clipped.endWeight H≤1 := by omega) :
    Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) y μ := by
  refine ⟨?_,by
    intro hχ hb₁
    have hu : Raw.index H=6 := by omega
    have ht := hlin hu hb₁.le
    have hb' : H.totalDegree≤16 := by omega
    have hd : 131071≤131071+D.natDegree := by omega
    by_cases he : Aster71.Contact.Triple.LineEight.summit H%2=0
    · have a := Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
      have b := Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
    have a := Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    have ho : Aster71.Contact.Triple.LineEight.summit H%2=1 := by omega
    have b := Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
  intro M
  have hu : (if χ≤31 then 6 else 7)=Raw.index H := by split <;> omega
  rw [Bevel.credit,if_pos (by omega : χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
  try dsimp only
  rw [hu,max_le_iff,max_le_iff,max_le_iff]
  have hv : ∀ n : ℕ, 1≤n → n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hn'
    split at hn' <;> omega
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
  refine ⟨?_,?_,?_,?_⟩
  · split
    next h =>
      obtain ⟨h₆,h₁⟩ := h
      split_ifs with h₇ h₈ h₉
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      exact Nat.zero_le _
    exact Nat.zero_le _
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hg ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
        (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _
  · split
    next h =>
      have hin := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
        (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have := τ.tight;omega)
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _

end Aster71.Swell
end

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Bevel
open Swell

def GapPairSpan (b χ r lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w z p Ycap l d c, SlopeTrim.PairCard χ b a w z p r Ycap g l d c ∧
      Tilt.TrimFunds b 6 a w z p 1 r l d c χ Ycap g L h

theorem GapPairSpan.ofCoverage {χ i j g b a w z p r Ycap l d c : ℕ}
    (card : SlopeTrim.PairCard χ b a w z p r Ycap g l d c)
    (cover : Tilt.TrimCoverage b 6 a w z p 1 r l d c χ Ycap i j g) :
    GapPairSpan b χ r i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,z,p,Ycap,l,d,c,card,cover h L hh hd hi hj⟩

theorem GapPairSpan.join {χ i j k g b r : ℕ}
    (a : GapPairSpan b χ r i j g) (c : GapPairSpan b χ r j k g) :
    GapPairSpan b χ r i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj|hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapPairPlan (b χ : ℕ) :=
  ∀ r,r=2 ∨ r=3 → ∀ g≤6,GapPairSpan b χ r (131071*b) ((b+6)*178344+1) g

end Aster71.Bevel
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


open Clipped Bevel

theorem mixed_pair_cases {F : MvPolynomial Coord E}
    (hn : pderiv 2 (pderiv 3 F)≠0) (hi : Census.idx F=6) :
    Bevel.topPair F=2 ∨ Bevel.topPair F=3 := by
  have hmax : Bevel.topPair F≤3 := by
    refine Finset.sup_le fun x hx => ?_
    rw [DoubleCut.tag_eq]
    have hi' : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val F _ hx).trans hi.le
    rw [Contact.ord_eq] at hi'
    omega
  have hv := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hn)
  obtain ⟨ν,hν,h₂⟩ := (mem_vars_iff_mem_support 2).mp hv
  have hν' : ν+Finsupp.single 3 1∈F.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have hlo := Koala73.Loom.highest DoubleCut.tag F _ hν'
  rw [DoubleCut.tag_eq] at hlo
  simp [Finsupp.single_apply] at hlo
  change _ ≤ Bevel.topPair F at hlo
  have hν₂ := Finsupp.mem_support_iff.mp h₂
  omega

theorem Trace.gapPairLine {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 7≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapPairPlan H.totalDegree χ) : False := by
  have hpair := mixed_pair_cases hmix ((Raw.base_index H).trans hu₆)
  rw [SlopeTrim.base_pair] at hpair
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor

  rw [hu₆] at hL
  have hpack :=
    hp (Bevel.topPair H) hpair (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨a,w,z,q₀,Ycap,l,d₀,c,p,hfund⟩ := hpack
  obtain ⟨L₀,m,e,δ,ξ,hY,he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hF
  have hF' : Flexible χ ξ H.totalDegree (Raw.index H) (altitude d H) D.natDegree l a w z q₀ L₀ 1 (Bevel.topPair H) (topSlope H) m e δ c := by
    rw [hu₆]
    exact hF
  clear hF
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hZ : Clipped.endWeight H=1 := by
    have hsep : pderiv 3 (toE H)≠0 := fun hz => hmix (by rw [hz,map_zero])
    have hvar := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hsep)
    obtain ⟨x,hx,hx₃⟩ := (mem_vars_iff_mem_support 3).mp hvar
    have h₁ := Koala73.Loom.highest Clipped.tag (toE H) _ hx
    rw [Clipped.tag_eq] at h₁
    change x 3≤Clipped.endWeight (toE H) at h₁
    have h₂ := Finsupp.mem_support_iff.mp hx₃
    rw [←Clipped.base_top (E:=E) H]
    omega
  have hGrade : topSlope H-H.totalDegree≤6 := by omega
  have hR (t : ℕ) := SlopeTrim.paired_rank_eq (H:=toE H) (z:=z) (p:=q₀) p.large p.allowY p.sizeB p.width6
    p.residual p.allowResidual hGrade (Raw.base_degree H) ((Raw.base_index H).trans hu₆)
    ((Clipped.base_top H).trans hZ) (SlopeTrim.base_pair H)
    ((SlopeTrim.base_slope H).trans (Nat.add_sub_of_le hG.1).symm) hw (t:=t)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_sliding hh.toAtom τ.positive
    hZ le_rfl (Or.inl rfl) rfl hY SlopeTrim.linear_ord
    (Lmax:=a+w-Ycap) (ω:=Banner.scaleLin)
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
    (τ.spill_seven hi hb hm hg hμ (Or.inl rfl) (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF' (by
      change ∑ t ∈ Finset.range (w+1),
        SlopeTrim.increment ⟨a,w,z,q₀,a+w-Ycap⟩
          (SlopeTrim.FrameBounds.residual ⟨a,w,z,q₀,a+w-Ycap⟩ (toE H))
          Banner.scaleLin (Banner.widthLin (toE H)) t * r t ≤ c
      simp_rw [hR]
      exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band
    (hh.toAtom.short g.seed) (by simpa only [hu₆] using pay) htop hmix hw hφ hf ρ h₀
    (SlopeTrim.widen_linear hroof) (by rw [hu₆]; exact p.toBasics) (by rw [hu₆]; exact hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end

section
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell

open Contact

private abbrev RowPos := ℕ × ℕ × ℕ

private def advance (w u q : ℕ) (p : RowPos) : List Node → RowPos
  | [] => p
  | ⟨j,y⟩ :: xs => advance w u q (max p.1 (stop w u q j),j,y) xs

def rowPrefix (f : ℕ → ℕ) (w u q : ℕ) (p : RowPos) : List Node → ℕ
  | [] => 0
  | ⟨j,y⟩ :: xs =>
    let s := max p.1 (stop w u q j)
    Contact.loop (fun n =>
      let t := p.1+n
      f t * (p.2.2+(q*t/(6*radius u)-p.2.1)*(y-p.2.2)/(j-p.2.1))) (s-p.1) +
      rowPrefix f w u q (s,j,y) xs

theorem rowSeries_append (f : ℕ → ℕ) (w u q : ℕ) (p : RowPos) (xs ys : List Node) :
    rowSeries f w u q p.1 p.2.1 p.2.2 (xs++ys) =
      rowPrefix f w u q p xs +
      (let r := advance w u q p xs
       rowSeries f w u q r.1 r.2.1 r.2.2 ys) := by
  induction xs generalizing p with
  | nil => simp [rowPrefix,advance]
  | cons n ns ih =>
    obtain ⟨j,y⟩ := n
    rw [List.cons_append,rowSeries,rowPrefix,advance,ih (max p.1 (stop w u q j),j,y),Nat.add_assoc]

theorem rowSeries_chunk {f : ℕ → ℕ} {w u q r i x r' i' x' A B : ℕ}
    {xs ys : List Node}
    (he : advance w u q (r,i,x) xs = (r',i',x'))
    (h₁ : rowPrefix f w u q (r,i,x) xs ≤ A)
    (h₂ : rowSeries f w u q r' i' x' ys ≤ B) :
    rowSeries f w u q r i x (xs++ys) ≤ A+B := by
  have hh := rowSeries_append f w u q (r,i,x) xs ys
  rw [he] at hh
  exact hh.le.trans (Nat.add_le_add h₁ h₂)

end Aster71.Swell
end
