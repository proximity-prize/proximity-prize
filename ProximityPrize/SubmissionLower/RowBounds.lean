import ProximityPrize.SubmissionLower.BevelSelectM
import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.Slateord7_14
import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.Slateord5_16

set_option linter.all false
set_option Elab.async false

section UnitRowBounds
section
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
end UnitRowBounds

section UnitBentmix6_27
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
local notation "bk0" => GapPairSpan.ofCoverage
local notation "bk1" => GapPairSpan.join
local notation "bk4" => Aster71.Swell.unpackNodes
private def pc7113bx167 : List Node := [⟨1,2817193⟩,⟨561,2860332⟩,⟨1123,3012937⟩,⟨1685,3259481⟩,⟨2247,3580625⟩,⟨2809,3958176⟩,⟨3370,4376626⟩,⟨3932,4826470⟩,⟨4494,5299055⟩,⟨5056,5788715⟩,⟨5618,6291396⟩,⟨6180,6804166⟩,⟨6741,7323943⟩,⟨7303,7850980⟩,⟨7865,8383147⟩,⟨8427,8919513⟩,⟨8989,9459357⟩,⟨9550,10001143⟩,⟨10112,10546349⟩,⟨10674,11093645⟩,⟨11236,11642736⟩,⟨11798,12193377⟩,⟨12360,12745366⟩,⟨12921,13297548⟩,⟨13483,13851750⟩,⟨14045,14406869⟩,⟨14607,14962802⟩,⟨15169,15519460⟩,⟨15730,16075777⟩,⟨16292,16633670⟩,⟨16854,17192090⟩,⟨17416,17750988⟩,⟨17978,18310320⟩,⟨18540,18870046⟩,⟨19101,19429137⟩,⟨19663,19989554⟩,⟨20225,20554493⟩,⟨20787,21120392⟩,⟨21349,21686294⟩,⟨21910,22251190⟩,⟨22472,22817095⟩,⟨23034,23383002⟩,⟨23596,23948910⟩,⟨24158,24514819⟩,⟨24720,25080729⟩,⟨25281,25645633⟩,⟨25843,26211546⟩,⟨26405,26777459⟩,⟨26967,27343373⟩,⟨27529,27909288⟩,⟨28090,28474197⟩,⟨28652,29040114⟩,⟨29214,29606031⟩,⟨29776,30171949⟩,⟨30338,30737868⟩,⟨30900,31303787⟩]
theorem bx167 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 0 1050000 850 213236770663938744221:=by
  have hp : Affine.ClipLin.linearPage 30 7 6 80000 30900 1050000 850 49666 0 2781783 pc7113bx167=true:=by decide +kernel
  exact SlopeTrim.pairCard hp (by decide) (by decide) (by decide) (by decide) (PairCalc.enough (by decide +kernel))
private theorem bx1 : GapPairSpan 7 30 2 917497 1309801 0 :=
  bk0 bx167 (Tilt.agreeTrim (xs:=[⟨68184,1584,1009819,640182627512591981,8919,7,25763847563310,29571952274978,0,0,0⟩,⟨67268,1408,1025920,643136125139097907,8673,7,4112569251316207,4467844379739160,0,0,0⟩,⟨67421,1408,1045240,647103274993659729,8167,7,4128634881867363,4181017692906680,0,0,0⟩,⟨67987,1465,1071564,652508277961287452,8342,7,1503011229688208,1371151441707672,0,0,0⟩,⟨68360,1474,1109861,660223447633963388,8185,7,1284627479418680,984253481345224,0,0,0⟩,⟨68752,1474,1157331,669818405214608219,7975,7,1339895354729192,783965338184390,0,0,0⟩,⟨69165,1474,1207267,680010964202245732,7825,7,1400690446972959,552717673897643,0,0,0⟩,⟨69523,1474,1250553,689040538560414315,7174,7,1480832104958722,339822452308661,0,0,0⟩,⟨69797,1474,1283602,695946120802536407,7144,7,1567241243991287,162066557472670,0,0,0⟩,⟨70013,1474,1309800,701331860214620964,7414,8,122791463171093,61821518328796,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx2 : GapPairSpan 7 30 2 1309801 1555303 0 :=
  bk0 bx167 (Tilt.agreeTrim (xs:=[⟨69864,1426,1336778,706654795704568355,7504,8,1344676187415158,538616309002509,0,0,0⟩,⟨70090,1426,1365071,712410146808889233,7444,8,1385352391642784,405389335490867,0,0,0⟩,⟨70308,1426,1392316,718093612790098746,6769,8,1424805193794870,268852191585782,0,0,0⟩,⟨70571,1434,1416977,723117558848986490,7397,8,1263463229094981,119548576105010,0,0,0⟩,⟨70746,1434,1438726,727614485264551475,7397,8,1295934994424979,15102697021363,0,0,0⟩,⟨70932,1434,1461842,732312323363711868,7397,0,0,0,0,0,0⟩,⟨71130,1434,1486450,737313146697097270,7397,0,0,0,0,0,0⟩,⟨71332,1434,1511555,742453024308518983,7277,0,0,0,0,0,0⟩,⟨71519,1434,1534796,747270455282879905,7067,9,31489360606380,4571377209611,0,0,0⟩,⟨71684,1434,1555302,751532721206724849,6917,9,60360250022316,4040994216505,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx3 : GapPairSpan 7 30 2 1555303 1773070 0 :=
  bk0 bx167 (Tilt.agreeTrim (xs:=[⟨71825,1434,1572826,755173412881255443,6887,9,87093507907914,8638119528,0,0,0⟩,⟨71544,1386,1592761,759072564874467720,6887,0,0,0,0,0,0⟩,⟨71721,1386,1615520,763655201767117501,6887,0,0,0,0,0,0⟩,⟨71909,1386,1639694,768649899488521410,6221,0,0,0,0,0,0⟩,⟨72098,1386,1663996,773611782975530290,6251,0,0,0,0,0,0⟩,⟨72283,1386,1687784,778482913406005757,6281,0,0,0,0,0,0⟩,⟨72460,1386,1710543,783152665773335916,6341,0,0,0,0,0,0⟩,⟨72626,1386,1731887,787543154630515753,6401,0,0,0,0,0,0⟩,⟨72860,1394,1751600,791629573090309567,6431,0,0,0,0,0,0⟩,⟨72538,1346,1773069,795832234271507946,6461,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx4 : GapPairSpan 7 30 2 1773070 2015253 0 :=
  bk0 bx167 (Tilt.agreeTrim (xs:=[⟨72717,1346,1796769,800610502124554945,6461,0,0,0,0,0,0⟩,⟨72911,1346,1822455,805837856324101827,6220,0,0,0,0,0,0⟩,⟨73104,1346,1848008,811092232882074809,6010,0,0,0,0,0,0⟩,⟨73291,1346,1872767,816184710152160447,5920,0,0,0,0,0,0⟩,⟨73470,1346,1896467,821055937363850644,5980,0,0,0,0,0,0⟩,⟨73638,1346,1918710,825642624779421153,6010,0,0,0,0,0,0⟩,⟨73346,1305,1940555,829990044951392729,6070,0,0,0,0,0,0⟩,⟨73523,1305,1964725,834849974875130887,6070,0,0,0,0,0,0⟩,⟨73707,1305,1989852,840021569557388034,5488,0,0,0,0,0,0⟩,⟨73893,1305,2015252,845200713136201206,5548,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx5 : GapPairSpan 7 30 2 2015253 2269899 0 :=
  bk0 bx167 (Tilt.agreeTrim (xs:=[⟨74173,1313,2040698,850400773759310237,5794,0,0,0,0,0,0⟩,⟨74361,1313,2066214,855563280209390066,6204,0,0,0,0,0,0⟩,⟨74542,1313,2090781,860688601685133711,5651,0,0,0,0,0,0⟩,⟨74309,1280,2113421,865273575096656102,5711,0,0,0,0,0,0⟩,⟨74387,1272,2137927,870183392603849320,5741,0,0,0,0,0,0⟩,⟨74573,1272,2163985,875448903775941250,5741,0,0,0,0,0,0⟩,⟨74768,1272,2191304,880980139649926650,5771,0,0,0,0,0,0⟩,⟨74962,1272,2218483,886582782518914403,5441,0,0,0,0,0,0⟩,⟨75150,1272,2244821,892015178267469442,5321,0,0,0,0,0,0⟩,⟨75329,1272,2269898,897182829501463226,5381,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx6 : GapPairSpan 7 30 2 2269899 2318473 0 :=
  bk0 bx167 (Tilt.agreeTrim (xs:=[⟨69990,850,2300061,901436025746942907,5429,0,0,0,0,0,0⟩,⟨70078,850,2318472,903982637355309656,5489,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx7 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 1 1050000 850 213236770663938744221 :=
  SlopeTrim.PairCard.zero_grade bx167 (by decide) (by decide)
private theorem bx8 : GapPairSpan 7 30 2 917497 1296767 1 :=
  bk0 bx7 (Tilt.agreeTrim (xs:=[⟨68112,1576,1007039,639682162037774281,8872,7,184136976461524,213306655040921,0,0,0⟩,⟨67234,1408,1021611,642292732728914774,9022,7,4094471838168813,4515486579676687,0,0,0⟩,⟨67376,1408,1039468,645901297393190589,8932,7,4117539723295704,4260443533425038,0,0,0⟩,⟨67892,1464,1060754,650360457811604716,8752,7,1507131424779340,1437059564255312,0,0,0⟩,⟨68210,1472,1093239,656898123460478117,8546,7,1301339174533827,1079572798252280,0,0,0⟩,⟨68567,1472,1136568,665623564440446262,8276,7,1351139535609006,897560657539457,0,0,0⟩,⟨68971,1472,1185442,675617197604369280,7764,7,1404583494898435,671193562465427,0,0,0⟩,⟨69341,1472,1230280,684867394589483880,7426,7,1510074725750712,463315239685553,0,0,0⟩,⟨69710,1480,1267814,692592479612522141,7956,7,1322399580888099,216391191184142,0,0,0⟩,⟨69951,1480,1296766,698618390220774980,7986,7,1360686567931787,72377828610385,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx9 : GapPairSpan 7 30 2 1296767 1535791 1 :=
  bk0 bx7 (Tilt.agreeTrim (xs:=[⟨70111,1474,1321649,703780714390494099,7576,8,129083924497145,59154930182231,0,0,0⟩,⟨69956,1426,1348324,709042895624842865,7516,8,1349379965992536,481067670752580,0,0,0⟩,⟨70174,1426,1375569,714605809379278258,7456,8,1388968016895594,350823785151256,0,0,0⟩,⟨70379,1426,1401190,719958388387975140,6800,8,1433881170337523,222025568333322,0,0,0⟩,⟨70626,1434,1423812,724587640138881584,7367,8,1261085459326147,86442736124540,0,0,0⟩,⟨70725,1426,1444432,728853596829646274,7091,9,86016017306705,42137820978267,0,0,0⟩,⟨70903,1426,1466678,733387161641607918,6941,9,117747595561233,47690327496026,0,0,0⟩,⟨71159,1434,1490054,738110681654385356,7360,0,0,0,0,0,0⟩,⟨71349,1434,1513668,742928896668868557,7360,0,0,0,0,0,0⟩,⟨71527,1434,1535790,747553815388386669,6818,9,18844561439199,2664249939192,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx10 : GapPairSpan 7 30 2 1535791 1745775 1 :=
  bk0 bx7 (Tilt.agreeTrim (xs:=[⟨71684,1434,1555302,751589050477587410,6818,9,49056672255297,3284243004152,0,0,0⟩,⟨71817,1434,1571832,755019074053784531,6818,9,74801212321784,291050859711,0,0,0⟩,⟨71527,1386,1590575,758690399243931336,6788,0,0,0,0,0,0⟩,⟨71694,1386,1612048,763013968903599889,6788,0,0,0,0,0,0⟩,⟨71878,1386,1635708,767875087113824714,6131,0,0,0,0,0,0⟩,⟨72063,1386,1659495,772730893340094727,6161,0,0,0,0,0,0⟩,⟨72245,1386,1682897,777521796240066786,6191,0,0,0,0,0,0⟩,⟨72419,1386,1705271,782114785860635985,6221,0,0,0,0,0,0⟩,⟨72583,1386,1726358,786455029331131721,6251,0,0,0,0,0,0⟩,⟨72734,1386,1745774,790460695521921473,6281,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx11 : GapPairSpan 7 30 2 1745775 1975651 1 :=
  bk0 bx7 (Tilt.agreeTrim (xs:=[⟨72474,1345,1765942,794452534085698624,6281,0,0,0,0,0,0⟩,⟨72644,1345,1788467,798987818095734953,6281,0,0,0,0,0,0⟩,⟨72830,1345,1813112,804003859018879612,5932,0,0,0,0,0,0⟩,⟨73016,1345,1837756,809059679786430192,5722,0,0,0,0,0,0⟩,⟨73200,1345,1862136,814052713263080612,5752,0,0,0,0,0,0⟩,⟨73377,1345,1885589,818868741343444299,5782,0,0,0,0,0,0⟩,⟨73545,1345,1907849,823451517622826750,5812,0,0,0,0,0,0⟩,⟨73792,1353,1928831,827780965036580996,6028,0,0,0,0,0,0⟩,⟨73424,1305,1951206,832186927030028230,5848,0,0,0,0,0,0⟩,⟨73603,1305,1975650,837136114575810234,5638,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx12 : GapPairSpan 7 30 2 1975651 2224861 1 :=
  bk0 bx7 (Tilt.agreeTrim (xs:=[⟨73786,1305,2000640,842256179516250623,5343,0,0,0,0,0,0⟩,⟨73969,1305,2025630,847361856093181089,5373,0,0,0,0,0,0⟩,⟨74245,1313,2050470,852441963408291447,5679,0,0,0,0,0,0⟩,⟨74427,1313,2075172,857479617152996963,5859,0,0,0,0,0,0⟩,⟨74599,1313,2098517,862316235114545597,5679,0,0,0,0,0,0⟩,⟨74196,1266,2121390,866927232409718526,4963,0,0,0,0,0,0⟩,⟨74467,1274,2145689,871842308401589864,5269,0,0,0,0,0,0⟩,⟨74650,1274,2171287,877008263190901304,5479,0,0,0,0,0,0⟩,⟨74839,1274,2197724,882374837638672830,5509,0,0,0,0,0,0⟩,⟨75033,1274,2224860,887897890245713315,5539,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx13 : GapPairSpan 7 30 2 2224861 2318473 1 :=
  bk0 bx7 (Tilt.agreeTrim (xs:=[⟨75219,1274,2250877,893277754787649804,5329,0,0,0,0,0,0⟩,⟨75395,1274,2275496,898387050173283059,5119,0,0,0,0,0,0⟩,⟨70078,850,2318472,904041910157692925,5119,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx14 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 2 1050000 850 213236770663938744221 :=
  SlopeTrim.PairCard.zero_grade bx167 (by decide) (by decide)
private theorem bx15 : GapPairSpan 7 30 2 917497 1279747 2 :=
  bk0 bx14 (Tilt.agreeTrim (xs:=[⟨68073,1576,1002629,638708079734810030,9769,7,172885507220167,203181228446564,0,0,0⟩,⟨67186,1408,1015489,641069108159213185,9594,7,4072339367465098,4586182023629812,0,0,0⟩,⟨67312,1408,1031435,644274339663426535,9474,7,4092756349890874,4360216253722281,0,0,0⟩,⟨67462,1408,1050475,648144717536611536,9076,7,4113627460363044,4083670967665011,0,0,0⟩,⟨68029,1465,1076691,653569259083904910,8986,7,1470555071048551,1312781628310054,0,0,0⟩,⟨68387,1473,1113897,661077359666608681,8799,7,1288354974877237,967273741418890,0,0,0⟩,⟨68763,1473,1159439,670303503473400312,8486,7,1342207865082159,774525169215558,0,0,0⟩,⟨69156,1473,1207029,680016187637566143,8276,7,1400844358029181,554050231494230,0,0,0⟩,⟨69496,1473,1248167,688590207420722097,7607,7,1487931294577982,354994533373988,0,0,0⟩,⟨69757,1473,1279746,695178393632428882,7487,7,1568696753571871,185291771994016,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx16 : GapPairSpan 7 30 2 1279747 1510902 2 :=
  bk0 bx14 (Tilt.agreeTrim (xs:=[⟨70013,1481,1303272,700058566127219255,8059,7,1330222142025643,37743348283335,0,0,0⟩,⟨69781,1425,1327416,704832143957165764,7661,8,1332099785350329,581152313047753,0,0,0⟩,⟨69988,1425,1353305,710099153631576419,7571,8,1369493055623784,462216444356422,0,0,0⟩,⟨70197,1425,1379444,715503881782356963,6993,8,1403899940161148,333842890052129,0,0,0⟩,⟨70453,1433,1403322,720404642302379442,7396,8,1243815883425761,182479534380612,0,0,0⟩,⟨70626,1433,1424838,724845593871018470,7366,8,1275537363331949,82441061198933,0,0,0⟩,⟨70781,1433,1444115,728832419620836611,7306,0,0,0,0,0,0⟩,⟨70952,1433,1465382,733147052394673989,7276,0,0,0,0,0,0⟩,⟨71133,1433,1487893,737727283455655493,7246,0,0,0,0,0,0⟩,⟨71318,1433,1510901,742430819503905711,7156,9,57193694904,13516260501,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx17 : GapPairSpan 7 30 2 1510902 1714643 2 :=
  bk0 bx14 (Tilt.agreeTrim (xs:=[⟨71490,1433,1532292,746880760125365706,6751,9,28808724705440,4457404609881,0,0,0⟩,⟨71642,1433,1551196,750790222317794703,6721,9,57798020688366,4774757141217,0,0,0⟩,⟨71773,1433,1567488,754171226864409917,6691,9,82883344022007,1695961980186,0,0,0⟩,⟨71472,1385,1584680,757558105417508838,6661,0,0,0,0,0,0⟩,⟨71627,1385,1604624,761572207906538825,6631,0,0,0,0,0,0⟩,⟨71798,1385,1626628,766044192973339728,6391,0,0,0,0,0,0⟩,⟨71973,1385,1649146,770663163905695696,6091,0,0,0,0,0,0⟩,⟨72148,1385,1671664,775273029410785339,6031,0,0,0,0,0,0⟩,⟨72319,1385,1693668,779782096727145564,6061,0,0,0,0,0,0⟩,⟨72482,1385,1714642,784094133210979428,6061,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx18 : GapPairSpan 7 30 2 1714643 1931832 2 :=
  bk0 bx14 (Tilt.agreeTrim (xs:=[⟨72716,1393,1734468,788172450697840897,6307,0,0,0,0,0,0⟩,⟨72857,1393,1752507,791925622947074427,6067,0,0,0,0,0,0⟩,⟨72526,1345,1772832,795895152042655749,6067,0,0,0,0,0,0⟩,⟨72696,1345,1795357,800438214280940519,6037,0,0,0,0,0,0⟩,⟨72879,1345,1819604,805364168752518548,5827,0,0,0,0,0,0⟩,⟨73062,1345,1843851,810345154227023714,5557,0,0,0,0,0,0⟩,⟨73241,1345,1867569,815211820667070255,5527,0,0,0,0,0,0⟩,⟨73413,1345,1890359,819895990079818310,5557,0,0,0,0,0,0⟩,⟨73575,1345,1911824,824321162137332210,5557,0,0,0,0,0,0⟩,⟨73726,1345,1931831,828453013621792434,5587,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx19 : GapPairSpan 7 30 2 1931832 2171333 2 :=
  bk0 bx14 (Tilt.agreeTrim (xs:=[⟨73434,1304,1954104,832818939849078772,5557,0,0,0,0,0,0⟩,⟨73607,1304,1977747,837644852496216583,5072,0,0,0,0,0,0⟩,⟨73783,1304,2001799,842544248793711864,5102,0,0,0,0,0,0⟩,⟨74056,1312,2026396,847563368222403293,5378,0,0,0,0,0,0⟩,⟨74239,1312,2051253,852624498781797706,5528,0,0,0,0,0,0⟩,⟨74421,1312,2075974,857692494836128448,5438,0,0,0,0,0,0⟩,⟨74589,1312,2098793,862436123116121736,5228,0,0,0,0,0,0⟩,⟨74256,1271,2121277,866926539958524797,5150,0,0,0,0,0,0⟩,⟨74429,1271,2145533,871817518921896665,5150,0,0,0,0,0,0⟩,⟨74613,1271,2171332,877032534218592188,5150,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx20 : GapPairSpan 7 30 2 2171333 2318473 2 :=
  bk0 bx14 (Tilt.agreeTrim (xs:=[⟨74803,1271,2197971,882465468220361234,4910,0,0,0,0,0,0⟩,⟨74990,1271,2224190,887859029037996530,4730,0,0,0,0,0,0⟩,⟨75170,1271,2249427,893051221169314895,4760,0,0,0,0,0,0⟩,⟨75342,1271,2273543,898026492473945297,4760,0,0,0,0,0,0⟩,⟨70045,850,2311587,903127643669190272,4790,0,0,0,0,0,0⟩,⟨70078,850,2318472,904079764314535786,4880,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx21 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 3 1050000 850 213236770663938744221 :=
  SlopeTrim.PairCard.zero_grade bx167 (by decide) (by decide)
private theorem bx22 : GapPairSpan 7 30 2 917497 1276117 3 :=
  bk0 bx21 (Tilt.agreeTrim (xs:=[⟨68071,1575,1003069,638761900510861864,10579,7,175884745634761,206410823943418,0,0,0⟩,⟨67185,1407,1016163,641154825157966871,10415,7,4076714810545468,4580627888876861,0,0,0⟩,⟨67311,1407,1032128,644438884095013367,9818,7,4094066282813452,4350788777155826,0,0,0⟩,⟨67456,1407,1050470,648226476330505944,9119,7,4119315320491019,4089395977037745,0,0,0⟩,⟨68016,1464,1075955,653373167406670188,9757,7,1499560190649449,1342885027145047,0,0,0⟩,⟨68371,1473,1112050,660672704748715986,9466,7,1270724918696138,962990617172907,0,0,0⟩,⟨68737,1473,1156333,669662959598152854,9056,7,1323502623339743,779412706311491,0,0,0⟩,⟨69122,1473,1202867,679193799427957489,8679,7,1380976919994759,568117881710032,0,0,0⟩,⟨69464,1473,1244206,687787814879160122,8052,7,1456870700594589,369597355164880,0,0,0⟩,⟨69727,1473,1276116,694419258925391027,7932,7,1539403777364990,203148400398881,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx23 : GapPairSpan 7 30 2 1276117 1496600 3 :=
  bk0 bx21 (Tilt.agreeTrim (xs:=[⟨69977,1481,1299058,699228450084054369,8045,7,1308331434008708,58153830982473,0,0,0⟩,⟨69735,1425,1321545,703702239558110079,7847,8,1311424819934159,601503275488294,0,0,0⟩,⟨69930,1425,1346051,708665283489508384,7697,8,1346614675180752,491758052273000,0,0,0⟩,⟨70132,1425,1371314,713829235953670134,7547,8,1383314071114532,371849032017622,0,0,0⟩,⟨70324,1425,1395327,718812306061875399,7029,8,1431632541277525,253696663179421,0,0,0⟩,⟨70560,1433,1416630,723230130424251810,7125,8,1249870931643794,119916930396167,0,0,0⟩,⟨70711,1433,1435409,727096339727975153,7275,8,1278848916075582,31085301564154,0,0,0⟩,⟨70799,1425,1454733,731048346730170910,6939,9,104953311588719,47290726514999,0,0,0⟩,⟨70963,1425,1475244,735226556901065647,6849,9,135853864613013,50584503239238,0,0,0⟩,⟨71203,1433,1496599,739576238864228175,7065,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx24 : GapPairSpan 7 30 2 1496600 1692511 3 :=
  bk0 bx21 (Tilt.agreeTrim (xs:=[⟨71376,1433,1518114,743976315087924302,7005,0,0,0,0,0,0⟩,⟨71534,1433,1537764,748052242026856267,6735,9,27990065334730,3746472978458,0,0,0⟩,⟨71673,1433,1555052,751647149985829067,6525,9,53608613578574,3640111243051,0,0,0⟩,⟨71574,1409,1569803,754661520555579834,6495,9,690613583388971,8032534850131,0,0,0⟩,⟨71485,1385,1586352,757952642957167796,6465,0,0,0,0,0,0⟩,⟨71634,1385,1605525,761815283361139738,6405,0,0,0,0,0,0⟩,⟨71802,1385,1627143,766218963413842908,5881,0,0,0,0,0,0⟩,⟨71973,1385,1649146,770708935678533246,5851,0,0,0,0,0,0⟩,⟨72144,1385,1671150,775211273879805258,5821,0,0,0,0,0,0⟩,⟨72310,1385,1692510,779593806561432886,5791,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx25 : GapPairSpan 7 30 2 1692511 1905067 3 :=
  bk0 bx21 (Tilt.agreeTrim (xs:=[⟨72469,1385,1712969,783800312073372564,5791,0,0,0,0,0,0⟩,⟨72617,1385,1732013,787727434988870863,5761,0,0,0,0,0,0⟩,⟨72835,1393,1749575,791374871601462114,6037,0,0,0,0,0,0⟩,⟨72496,1345,1768857,795150772583995668,5767,0,0,0,0,0,0⟩,⟨72658,1345,1790322,799482706734063603,5677,0,0,0,0,0,0⟩,⟨72834,1345,1813642,804196271693759290,5647,0,0,0,0,0,0⟩,⟨73014,1345,1837491,809069620627587154,5497,0,0,0,0,0,0⟩,⟨73191,1345,1860944,813891885842308015,5257,0,0,0,0,0,0⟩,⟨73362,1345,1883601,818552129067151430,5197,0,0,0,0,0,0⟩,⟨73524,1345,1905066,822976611377706084,5167,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx26 : GapPairSpan 7 30 2 1905067 2133413 3 :=
  bk0 bx21 (Tilt.agreeTrim (xs:=[⟨73676,1345,1925206,827136077943869932,5167,0,0,0,0,0,0⟩,⟨73377,1304,1946315,831304958554009764,5167,0,0,0,0,0,0⟩,⟨73546,1304,1969410,835964066942699186,5107,0,0,0,0,0,0⟩,⟨73719,1304,1993053,840787885971889634,4927,0,0,0,0,0,0⟩,⟨73987,1312,2017024,845714134602817795,4807,0,0,0,0,0,0⟩,⟨74166,1312,2041337,850659324840232212,5047,0,0,0,0,0,0⟩,⟨74345,1312,2065651,855631034326079394,5047,0,0,0,0,0,0⟩,⟨74517,1312,2089013,860452869063543500,4837,0,0,0,0,0,0⟩,⟨74675,1312,2110474,864913328142018754,4687,0,0,0,0,0,0⟩,⟨74367,1273,2133412,869434442052275640,4649,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx27 : GapPairSpan 7 30 2 2133413 2318473 3 :=
  bk0 bx21 (Tilt.agreeTrim (xs:=[⟨74541,1273,2157770,874360637403746033,4649,0,0,0,0,0,0⟩,⟨74724,1273,2183387,879554577583371092,4649,0,0,0,0,0,0⟩,⟨74913,1273,2209845,884932648166626574,4649,0,0,0,0,0,0⟩,⟨75099,1273,2235883,890285108292646678,4379,0,0,0,0,0,0⟩,⟨75276,1273,2260660,895402973693004564,4289,0,0,0,0,0,0⟩,⟨75443,1273,2284038,900239433664823943,4289,0,0,0,0,0,0⟩,⟨70078,850,2318472,904128160606721020,4289,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx28 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 4 1050000 850 213236770663938744221 :=
  SlopeTrim.PairCard.zero_grade bx167 (by decide) (by decide)
private theorem bx29 : GapPairSpan 7 30 2 917497 1333151 4 :=
  bk0 bx28 (Tilt.agreeTrim (xs:=[⟨68401,1572,1042452,646772043305343977,11437,4,4520345702786602,105497264898866,0,0,0⟩,⟨67926,1463,1065746,651219630381918535,11166,7,1516502893814232,1417116603394735,0,0,0⟩,⟨68261,1472,1099518,658041539307021306,10830,7,1268260462689650,1021753172440920,0,0,0⟩,⟨68614,1472,1142173,666717963533537419,10300,7,1311187084048389,842985296570828,0,0,0⟩,⟨68996,1472,1188509,676177403578576563,9776,7,1365609953697668,636592490966067,0,0,0⟩,⟨69350,1472,1231370,685083240021128008,8891,7,1441180968968267,436185066520470,0,0,0⟩,⟨69631,1472,1265392,692150904963477281,8771,7,1530130967598517,264520550497549,0,0,0⟩,⟨69897,1480,1290333,697417122887158458,8486,7,1305542648005310,101482553628556,0,0,0⟩,⟨69898,1458,1310625,701579450696950193,8258,8,468787038931204,234543735038989,0,0,0⟩,⟨69835,1426,1333150,706085915800620650,8012,8,1289620780477907,534411602035886,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx30 : GapPairSpan 7 30 2 1333151 1537904 4 :=
  bk0 bx28 (Tilt.agreeTrim (xs:=[⟨70025,1426,1356948,710934536695452867,7802,8,1324661688153885,428676700558313,0,0,0⟩,⟨70216,1426,1380818,715832416905067194,7562,8,1359989110929657,316272797277849,0,0,0⟩,⟨70399,1426,1403689,720542981010225119,7352,8,1394014249475058,202563441432967,0,0,0⟩,⟨70559,1426,1423686,724700997626419674,7142,8,1446692493752068,99860766122603,0,0,0⟩,⟨70699,1426,1441183,728336286556768693,6992,9,49142896445853,24683364990726,0,0,0⟩,⟨70852,1426,1460305,732226258732499830,6842,9,78039420128323,33504877537469,0,0,0⟩,⟨71012,1426,1480301,736308474226351376,6692,9,108425904286764,38280204268052,0,0,0⟩,⟨71172,1426,1500298,740405860679586338,6542,9,138984218976158,38466877073654,0,0,0⟩,⟨71326,1426,1519544,744362203561069320,6422,9,168607060860131,34286900330855,0,0,0⟩,⟨71544,1434,1537903,748144838196457520,6512,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx31 : GapPairSpan 7 30 2 1537904 1724080 4 :=
  bk0 bx28 (Tilt.agreeTrim (xs:=[⟨71676,1434,1554308,751554141513141677,6212,9,17994456737464,1272923300703,0,0,0⟩,⟨71535,1406,1568303,754408093132572993,6152,9,756312058053571,13124326904623,0,0,0⟩,⟨71439,1382,1583964,757543149914091316,5802,0,0,0,0,0,0⟩,⟨71571,1382,1600986,760991690138462318,5742,0,0,0,0,0,0⟩,⟨71791,1390,1619713,764792894441965766,5905,0,0,0,0,0,0⟩,⟨71948,1390,1639843,768881401159338504,5815,0,0,0,0,0,0⟩,⟨72112,1390,1660870,773162778671031032,5725,0,0,0,0,0,0⟩,⟨72280,1390,1682410,777559876842875348,5635,0,0,0,0,0,0⟩,⟨72449,1390,1704077,781993049202155476,5575,0,0,0,0,0,0⟩,⟨72605,1390,1724079,786132183097565741,5335,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx32 : GapPairSpan 7 30 2 1724080 1931321 4 :=
  bk0 bx28 (Tilt.agreeTrim (xs:=[⟨72745,1390,1742028,789856454046225591,5215,0,0,0,0,0,0⟩,⟨72397,1342,1759767,793371268464042673,5185,0,0,0,0,0,0⟩,⟨72549,1342,1779952,797436098760910884,5005,0,0,0,0,0,0⟩,⟨72708,1342,1801066,801735733839706704,4765,0,0,0,0,0,0⟩,⟨72956,1350,1822859,806196900054365273,4831,0,0,0,0,0,0⟩,⟨73126,1350,1845301,810761863300951803,4921,0,0,0,0,0,0⟩,⟨73299,1350,1868139,815424657410334474,4891,0,0,0,0,0,0⟩,⟨73471,1350,1890844,820073787995600375,4831,0,0,0,0,0,0⟩,⟨73632,1350,1912097,824471270177685770,4591,0,0,0,0,0,0⟩,⟨73700,1343,1931320,828445683220919409,4513,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx33 : GapPairSpan 7 30 2 1931321 2164294 4 :=
  bk0 bx28 (Tilt.agreeTrim (xs:=[⟨73487,1310,1952155,832564487518056886,4477,0,0,0,0,0,0⟩,⟨73651,1310,1974465,837078881389183345,4417,0,0,0,0,0,0⟩,⟨73824,1310,1997999,841851574507294183,4387,0,0,0,0,0,0⟩,⟨74004,1310,2022486,846831129219631563,4327,0,0,0,0,0,0⟩,⟨74188,1310,2047516,851933592222626376,4297,0,0,0,0,0,0⟩,⟨74365,1310,2071595,856894822920231085,4177,0,0,0,0,0,0⟩,⟨74530,1310,2094041,861542425615505413,3997,0,0,0,0,0,0⟩,⟨74191,1269,2115565,865857681410824440,3967,0,0,0,0,0,0⟩,⟨74358,1269,2139016,870578422308640073,3937,0,0,0,0,0,0⟩,⟨74538,1269,2164293,875679014657484308,3907,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx34 : GapPairSpan 7 30 2 2164294 2318473 4 :=
  bk0 bx28 (Tilt.agreeTrim (xs:=[⟨74720,1269,2189851,880903518724399978,3667,0,0,0,0,0,0⟩,⟨74900,1269,2215128,886082559439323068,3607,0,0,0,0,0,0⟩,⟨75077,1269,2239984,891187322715378460,3577,0,0,0,0,0,0⟩,⟨75353,1277,2264182,896179962629708106,3793,0,0,0,0,0,0⟩,⟨75518,1277,2287208,900940384370761337,3553,0,0,0,0,0,0⟩,⟨70078,850,2318472,904162486851995468,3553,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx35 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 5 1050000 850 213236770663938744221 :=
  SlopeTrim.PairCard.zero_grade bx167 (by decide) (by decide)
private theorem bx36 : GapPairSpan 7 30 2 917497 1351469 5 :=
  bk0 bx35 (Tilt.agreeTrim (xs:=[⟨68357,1556,1048553,647829351685947122,13685,3,7456382724827179,483545327461,0,0,0⟩,⟨68164,1475,1085393,654898109212252141,13535,7,1171975813319165,1007332131689583,0,0,0⟩,⟨68539,1475,1130682,664169353463537204,12547,7,1213883944458343,833637614261423,0,0,0⟩,⟨68935,1475,1178627,674006425910183118,11678,7,1259337950253757,634525812085597,0,0,0⟩,⟨69303,1475,1222994,683215815208981928,10909,7,1303395460437543,436129135924299,0,0,0⟩,⟨69608,1475,1259945,690888937772103572,10366,7,1350756300318418,261578153937013,0,0,0⟩,⟨69843,1475,1288339,696890905812356590,9552,7,1397000582187866,119218063446520,0,0,0⟩,⟨70004,1475,1307793,700982276891001419,9402,7,1445678340300266,16086745142577,0,0,0⟩,⟨69809,1427,1328988,705183967796764589,9102,8,1236271174056804,531931818143421,0,0,0⟩,⟨69989,1427,1351468,709833927287090646,8342,8,1274887610934889,439220141625834,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx37 : GapPairSpan 7 30 2 1351469 1544176 5 :=
  bk0 bx35 (Tilt.agreeTrim (xs:=[⟨70171,1427,1374198,714502186503654388,8012,8,1310474356013912,337851670846894,0,0,0⟩,⟨70347,1427,1396179,719029132554527038,7742,8,1344578379315539,233899930013836,0,0,0⟩,⟨70511,1427,1416570,723297081310587637,7011,8,1377900505792866,132515905958343,0,0,0⟩,⟨70655,1427,1434645,727005845058805668,7131,8,1408036659049178,38329122920894,0,0,0⟩,⟨70798,1427,1452505,730680694626762569,6831,9,31293519450706,14366459599815,0,0,0⟩,⟨70950,1427,1471488,734553138240078774,6621,9,60752418677720,23491318385499,0,0,0⟩,⟨71105,1427,1490846,738517061366399573,6381,9,90944734435054,28450065201114,0,0,0⟩,⟨71257,1427,1509830,742417647158765022,6141,9,120638568871522,29002700376209,0,0,0⟩,⟨71401,1427,1527814,746125534931357442,5901,9,148870416492315,25576880714343,0,0,0⟩,⟨71532,1427,1544175,749510930289554058,5631,9,174666635518401,19107494761509,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx38 : GapPairSpan 7 30 2 1544176 1726231 5 :=
  bk0 bx35 (Tilt.agreeTrim (xs:=[⟨71648,1427,1558662,752511832182047133,5511,9,197469804846279,10689149973940,0,0,0⟩,⟨71381,1386,1571801,755160091683122041,5216,9,1268047215020963,5083914272258,0,0,0⟩,⟨71498,1386,1586846,758193410834004278,5096,0,0,0,0,0,0⟩,⟨71633,1386,1604205,761694766281760471,4946,0,0,0,0,0,0⟩,⟨71785,1386,1623749,765645241323599267,4796,0,0,0,0,0,0⟩,⟨71951,1386,1645094,769969861603652329,4646,0,0,0,0,0,0⟩,⟨72119,1386,1666696,774386246500007727,4556,0,0,0,0,0,0⟩,⟨72282,1386,1687655,778691103653028575,4376,0,0,0,0,0,0⟩,⟨72437,1386,1707585,782793542203982593,4256,0,0,0,0,0,0⟩,⟨72582,1386,1726230,786640400870931470,4136,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx39 : GapPairSpan 7 30 2 1726231 1931724 5 :=
  bk0 bx35 (Tilt.agreeTrim (xs:=[⟨72715,1386,1743331,790176057614798040,4046,0,0,0,0,0,0⟩,⟨72435,1345,1760774,793639002415419455,3956,0,0,0,0,0,0⟩,⟨72583,1345,1780384,797589603152443016,3866,0,0,0,0,0,0⟩,⟨72746,1345,1801982,801950777053268314,3776,0,0,0,0,0,0⟩,⟨72922,1345,1825301,806672733322821226,3626,0,0,0,0,0,0⟩,⟨73096,1345,1848356,811394551334471675,3536,0,0,0,0,0,0⟩,⟨73266,1345,1870881,816019909062190905,3446,0,0,0,0,0,0⟩,⟨73429,1345,1892479,820465996094660964,3356,0,0,0,0,0,0⟩,⟨73582,1345,1912751,824648884813708788,3296,0,0,0,0,0,0⟩,⟨73359,1312,1931723,828484421618502846,3266,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx40 : GapPairSpan 7 30 2 1931724 2161378 5 :=
  bk0 bx35 (Tilt.agreeTrim (xs:=[⟨73425,1304,1952874,832713397434626095,3176,0,0,0,0,0,0⟩,⟨73592,1304,1975697,837324823985880192,3056,0,0,0,0,0,0⟩,⟨73763,1304,1999066,842088421197655405,2966,0,0,0,0,0,0⟩,⟨73935,1304,2022572,846891674957457744,2906,0,0,0,0,0,0⟩,⟨74203,1312,2046363,851776189786350645,2966,0,0,0,0,0,0⟩,⟨74377,1312,2069997,856613307725731877,2906,0,0,0,0,0,0⟩,⟨74544,1312,2092681,861288955493629353,2756,0,0,0,0,0,0⟩,⟨74203,1271,2113846,865546876427553263,2726,0,0,0,0,0,0⟩,⟨74367,1271,2136841,870181693833583959,2696,0,0,0,0,0,0⟩,⟨74542,1271,2161377,875139417113907623,2636,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx41 : GapPairSpan 7 30 2 2161378 2318473 5 :=
  bk0 bx35 (Tilt.agreeTrim (xs:=[⟨74727,1271,2187315,880393347063304050,2606,0,0,0,0,0,0⟩,⟨74912,1271,2213254,885699847126248330,2456,0,0,0,0,0,0⟩,⟨75092,1271,2238491,890890020101816698,2426,0,0,0,0,0,0⟩,⟨75264,1271,2262607,895861636125492174,2396,0,0,0,0,0,0⟩,⟨75428,1271,2285601,900612975573560177,2366,0,0,0,0,0,0⟩,⟨70078,850,2318472,904183502458543494,2336,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx42 : SlopeTrim.PairCard 30 7 80000 30900 8900 13750 2 0 6 1050000 850 213236770663938744221 :=
  SlopeTrim.PairCard.zero_grade bx167 (by decide) (by decide)
private theorem bx43 : GapPairSpan 7 30 2 917497 1395658 6 :=
  bk0 bx42 (Tilt.agreeTrim (xs:=[⟨68523,1522,1092546,652259561499505372,13733,2,13490258323778992,4482017702901959,0,0,0⟩,⟨69281,1526,1178015,674072546770302809,13733,2,13300337375694144,82497972766413,0,0,0⟩,⟨69311,1470,1228262,683994223153208749,13397,7,1446416411067753,454918442763191,0,0,0⟩,⟨69671,1478,1264883,691782494674086861,12239,7,1238222164807910,216461208902939,0,0,0⟩,⟨69884,1478,1290478,697238556257648345,11455,7,1265635826322983,97680450585047,0,0,0⟩,⟨69613,1421,1310157,701229345457977877,10871,8,1328727154664007,667161495229702,0,0,0⟩,⟨69785,1421,1331785,705621061020853912,10631,8,1354130906662032,568195278965747,0,0,0⟩,⟨69961,1421,1353776,710257850331384205,9483,8,1405653327807882,471895298438006,0,0,0⟩,⟨70196,1429,1375229,714615547161304369,9905,8,1219207036811368,309527079444389,0,0,0⟩,⟨70359,1429,1395657,719123026328140115,234,8,1299035121293217,228564056146729,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx44 : GapPairSpan 7 30 2 1395658 1567539 6 :=
  bk0 bx42 (Tilt.agreeTrim (xs:=[⟨70512,1429,1414738,723050790175641563,0,8,1327589449048390,136955266840422,0,0,0⟩,⟨70649,1429,1431824,726579749953598817,0,8,1353262060648662,51400872565760,0,0,0⟩,⟨70782,1429,1448412,729981604264638472,0,0,0,0,0,0,0⟩,⟨70931,1429,1466994,733746655145975021,0,9,4505034234923,1819205909883,0,0,0⟩,⟨71085,1429,1486201,737665052543867784,0,9,33859671173812,11192223994758,0,0,0⟩,⟨71237,1429,1505157,741546634836715809,0,9,62996683881662,16268007337070,0,0,0⟩,⟨71382,1429,1523241,745262493636862784,0,9,90946618130311,17211733520747,0,0,0⟩,⟨71515,1429,1539829,748682025702282005,0,9,116715206629007,14702935289419,0,0,0⟩,⟨71633,1429,1554545,751724862712396516,0,9,139682999293491,9754854843391,0,0,0⟩,⟨71375,1389,1567538,754341307323635833,0,9,1183953216060416,24000272331791,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx45 : GapPairSpan 7 30 2 1567539 1751037 6 :=
  bk0 bx42 (Tilt.agreeTrim (xs:=[⟨71483,1389,1581395,757155500750895672,0,0,0,0,0,0,0⟩,⟨71606,1389,1597176,760339164258540991,0,0,0,0,0,0,0⟩,⟨71743,1389,1614754,763892625342980312,0,0,0,0,0,0,0⟩,⟨71892,1389,1633872,767766197347890436,0,0,0,0,0,0,0⟩,⟨72051,1389,1654272,771909884098675424,0,0,0,0,0,0,0⟩,⟨72216,1389,1675442,776220965729491006,0,0,0,0,0,0,0⟩,⟨72383,1389,1696869,780597587805668279,0,0,0,0,0,0,0⟩,⟨72538,1389,1716757,784702154728561180,0,0,0,0,0,0,0⟩,⟨72679,1389,1734848,788444668048400776,0,0,0,0,0,0,0⟩,⟨72664,1375,1751036,791769390091319276,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx46 : GapPairSpan 7 30 2 1751037 1960837 6 :=
  bk0 bx42 (Tilt.agreeTrim (xs:=[⟨72481,1343,1769569,795420698065179678,0,0,0,0,0,0,0⟩,⟨72638,1343,1790402,799614540113986470,0,0,0,0,0,0,0⟩,⟨72802,1343,1812164,804035717710495186,0,0,0,0,0,0,0⟩,⟨72969,1343,1834325,808559394379022490,0,0,0,0,0,0,0⟩,⟨73135,1343,1856352,813067468470319751,0,0,0,0,0,0,0⟩,⟨73385,1351,1878066,817543759282885319,0,0,0,0,0,0,0⟩,⟨73546,1351,1899304,821898427126054017,0,0,0,0,0,0,0⟩,⟨73699,1351,1919486,826057252440391394,0,0,0,0,0,0,0⟩,⟨73314,1303,1939227,829977761542101242,0,0,0,0,0,0,0⟩,⟨73472,1303,1960836,834332341033926837,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx47 : GapPairSpan 7 30 2 1960837 2197072 6 :=
  bk0 bx42 (Tilt.agreeTrim (xs:=[⟨73636,1303,1983266,838892596789059176,0,0,0,0,0,0,0⟩,⟨73899,1311,2006635,843667959909932834,0,0,0,0,0,0,0⟩,⟨74075,1311,2030559,848539765374115018,0,0,0,0,0,0,0⟩,⟨74254,1311,2054891,853507246591374632,0,0,0,0,0,0,0⟩,⟨74427,1311,2078408,858340635152836468,0,0,0,0,0,0,0⟩,⟨74588,1311,2100293,862873859814350227,0,0,0,0,0,0,0⟩,⟨74250,1270,2122142,867219734872839913,0,0,0,0,0,0,0⟩,⟨74419,1270,2145855,871999818091967373,0,0,0,0,0,0,0⟩,⟨74600,1270,2171253,877131902180064766,0,0,0,0,0,0,0⟩,⟨74784,1270,2197071,882395587561455158,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx48 : GapPairSpan 7 30 2 2197072 2318473 6 :=
  bk0 bx42 (Tilt.agreeTrim (xs:=[⟨74965,1270,2222469,887606119343181266,0,0,0,0,0,0,0⟩,⟨75141,1270,2247165,892685332292915882,0,0,0,0,0,0,0⟩,⟨75310,1270,2270879,897574168092301328,0,0,0,0,0,0,0⟩,⟨69997,850,2301528,901835803796452004,0,0,0,0,0,0,0⟩,⟨70078,850,2318472,904187698352533565,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private def pc7113bx168 : List Node := [⟨1,2817193⟩,⟨561,2860332⟩,⟨1123,3012937⟩,⟨1685,3259481⟩,⟨2247,3580625⟩,⟨2809,3958176⟩,⟨3370,4376626⟩,⟨3932,4826470⟩,⟨4494,5299055⟩,⟨5056,5788715⟩,⟨5618,6291396⟩,⟨6180,6804166⟩,⟨6741,7323943⟩,⟨7303,7850980⟩,⟨7865,8383147⟩,⟨8427,8919513⟩,⟨8989,9459357⟩,⟨9550,10001143⟩,⟨10112,10546349⟩,⟨10674,11093645⟩,⟨11236,11642736⟩,⟨11798,12193377⟩,⟨12360,12745366⟩,⟨12921,13297548⟩,⟨13483,13851750⟩,⟨14045,14406869⟩,⟨14607,14962802⟩,⟨15169,15519460⟩,⟨15730,16075777⟩,⟨16292,16633670⟩,⟨16854,17192090⟩,⟨17416,17750988⟩,⟨17978,18310320⟩,⟨18540,18870046⟩,⟨19101,19429137⟩,⟨19663,19989554⟩,⟨20225,20554493⟩,⟨20787,21120392⟩,⟨21349,21686294⟩,⟨21910,22251190⟩,⟨22472,22817095⟩,⟨23034,23383002⟩,⟨23596,23948910⟩,⟨24158,24514819⟩,⟨24720,25080729⟩,⟨25281,25645633⟩,⟨25843,26211546⟩,⟨26405,26777459⟩,⟨26967,27343373⟩,⟨27529,27909288⟩,⟨28090,28474197⟩,⟨28652,29040114⟩,⟨29214,29606031⟩,⟨29776,30171949⟩,⟨30338,30737868⟩,⟨30900,31303787⟩]
theorem bx168 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 0 1050000 850 216947642269889956140:=by
  have hp : Affine.ClipLin.linearPage 30 7 6 80000 30900 1050000 850 49666 0 2781783 pc7113bx168=true:=by decide +kernel
  exact SlopeTrim.pairCard hp (by decide) (by decide) (by decide) (by decide) (PairCalc.enough (by decide +kernel))
private theorem bx50 : GapPairSpan 7 30 3 917497 1482046 0 :=
  bk0 bx168 (Tilt.agreeTrim (xs:=[⟨68409,1541,1065320,655249730658080325,8854,0,0,0,0,0,0⟩,⟨68609,1487,1129668,667942380699285605,7780,7,58914985654034,40687892275915,0,0,0⟩,⟨68817,1439,1194660,680585035150814293,7690,7,1285967414516877,569292138880476,0,0,0⟩,⟨69297,1439,1254108,692694574589283794,6981,7,1346396560911755,290713265002163,0,0,0⟩,⟨69655,1439,1298409,701782117034712510,6981,7,1455776399870036,68311712245183,0,0,0⟩,⟨69987,1439,1339564,710043322074662727,7221,8,115184458771309,44913520134837,0,0,0⟩,⟨69924,1392,1378290,717607781183469416,7202,8,1336837954232560,323780740936963,0,0,0⟩,⟨70270,1400,1414195,724894264737164098,7282,8,1188568753103725,125075750820615,0,0,0⟩,⟨70527,1400,1446911,731519536423385874,7282,0,0,0,0,0,0⟩,⟨70803,1400,1482045,738531704952966086,7282,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx51 : GapPairSpan 7 30 3 1482046 1791618 0 :=
  bk0 bx168 (Tilt.agreeTrim (xs:=[⟨71084,1400,1517815,745698892406286318,7312,0,0,0,0,0,0⟩,⟨71340,1400,1550404,752387836785474318,6739,9,32105071892479,2749231925363,0,0,0⟩,⟨71558,1400,1578155,758039674031954628,6769,0,0,0,0,0,0⟩,⟨71346,1352,1607875,763864140993718480,6130,0,0,0,0,0,0⟩,⟨71660,1360,1639292,770079516106644028,6818,0,0,0,0,0,0⟩,⟨71908,1360,1671790,776578529264368384,6848,0,0,0,0,0,0⟩,⟨72155,1360,1704156,783071561740186101,6908,0,0,0,0,0,0⟩,⟨72389,1360,1734820,789354202714026932,6317,0,0,0,0,0,0⟩,⟨72110,1312,1762072,794720392649135552,6377,0,0,0,0,0,0⟩,⟨72410,1320,1791617,800616884896448126,6412,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx52 : GapPairSpan 7 30 3 1791618 2101176 0 :=
  bk0 bx168 (Tilt.agreeTrim (xs:=[⟨72642,1320,1822938,806861786218439695,6412,0,0,0,0,0,0⟩,⟨72880,1320,1855070,813286866882954141,6442,0,0,0,0,0,0⟩,⟨73119,1320,1887336,819757471721644789,6502,0,0,0,0,0,0⟩,⟨73341,1320,1917308,825919019934583827,5948,0,0,0,0,0,0⟩,⟨73092,1279,1945542,831473898976260902,6008,0,0,0,0,0,0⟩,⟨73312,1279,1976195,837546927874498717,6038,0,0,0,0,0,0⟩,⟨73546,1279,2008799,844054460322857717,5888,0,0,0,0,0,0⟩,⟨73776,1279,2040845,850540056655181012,5618,0,0,0,0,0,0⟩,⟨73998,1279,2071777,856795680507749164,5588,0,0,0,0,0,0⟩,⟨74209,1279,2101175,862750360919941432,5648,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx53 : GapPairSpan 7 30 3 2101176 2318473 0 :=
  bk0 bx168 (Tilt.agreeTrim (xs:=[⟨74027,1247,2130255,868470845735152357,5678,0,0,0,0,0,0⟩,⟨74243,1247,2161123,874606119300979163,5708,0,0,0,0,0,0⟩,⟨74467,1247,2193133,880988356104172572,5738,0,0,0,0,0,0⟩,⟨74696,1247,2225858,887533600034412902,5768,0,0,0,0,0,0⟩,⟨74916,1247,2257297,893922206563529344,5588,0,0,0,0,0,0⟩,⟨75123,1247,2286878,899963087729521398,5348,0,0,0,0,0,0⟩,⟨70078,850,2318472,903331618268755090,5438,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx54 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 1 1050000 850 216947642269889956140 :=
  SlopeTrim.PairCard.zero_grade bx168 (by decide) (by decide)
private theorem bx55 : GapPairSpan 7 30 3 917497 1476595 1 :=
  bk0 bx54 (Tilt.agreeTrim (xs:=[⟨68398,1533,1069844,656286067593340796,8390,0,0,0,0,0,0⟩,⟨68614,1485,1131852,668385149836180595,8059,7,99879876687628,68146953524001,0,0,0⟩,⟨68813,1437,1195891,680849309625186929,7849,7,1324943781922260,580325012575271,0,0,0⟩,⟨69270,1437,1252567,692412241975739055,7174,7,1426033161658206,316291222069904,0,0,0⟩,⟨69685,1445,1296562,701358492306733834,7801,7,1251305783272625,67533394705738,0,0,0⟩,⟨69999,1444,1336247,709364571595984158,7825,0,0,0,0,0,0⟩,⟨69921,1396,1373826,716750611249047502,7435,8,1223578099340461,317185400927280,0,0,0⟩,⟨70202,1396,1409699,724005613186970342,7285,8,1271204195626315,155573932663282,0,0,0⟩,⟨70453,1396,1441742,730511558128059170,7255,8,1315697010922296,195740445808,0,0,0⟩,⟨70726,1396,1476594,737519164654095630,6818,9,20558196455119,7548869607455,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx56 : GapPairSpan 7 30 3 1476595 1780885 1 :=
  bk0 bx54 (Tilt.agreeTrim (xs:=[⟨70996,1396,1511063,744457162401293134,6758,9,69221984112523,16316059785189,0,0,0⟩,⟨71245,1396,1542850,750895468332301199,6698,9,114495792466115,13103877126954,0,0,0⟩,⟨71462,1396,1570553,756530658308171042,6698,9,154984065390420,1359208550768,0,0,0⟩,⟨71304,1355,1598689,762017644511778962,6710,0,0,0,0,0,0⟩,⟨71543,1355,1630123,768255645950207288,6710,0,0,0,0,0,0⟩,⟨71794,1355,1663135,774924480584534891,6078,0,0,0,0,0,0⟩,⟨72037,1355,1695095,781363592653895449,6138,0,0,0,0,0,0⟩,⟨72264,1355,1724950,787403764249441021,6168,0,0,0,0,0,0⟩,⟨72471,1355,1752175,792926808064078848,6228,0,0,0,0,0,0⟩,⟨72269,1314,1780884,798499863785781216,6240,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx57 : GapPairSpan 7 30 3 1780885 2084337 1 :=
  bk0 bx54 (Tilt.agreeTrim (xs:=[⟨72498,1314,1811942,804734630193164565,5663,0,0,0,0,0,0⟩,⟨72728,1314,1843135,810993656282593005,5693,0,0,0,0,0,0⟩,⟨72954,1314,1873786,817165279491326840,5723,0,0,0,0,0,0⟩,⟨73259,1322,1903284,823142084322586212,5879,0,0,0,0,0,0⟩,⟨73466,1322,1931188,828799910118744768,5789,0,0,0,0,0,0⟩,⟨73228,1282,1959787,834404359546566658,5463,0,0,0,0,0,0⟩,⟨73447,1282,1990230,840428333591764638,5823,0,0,0,0,0,0⟩,⟨73674,1282,2021784,846726875297675530,5853,0,0,0,0,0,0⟩,⟨73905,1282,2053894,853161122502377604,5853,0,0,0,0,0,0⟩,⟨74124,1282,2084336,859370160286138516,5493,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx58 : GapPairSpan 7 30 3 2084337 2318473 1 :=
  bk0 bx54 (Tilt.agreeTrim (xs:=[⟨74327,1282,2112554,865119279713027374,5433,0,0,0,0,0,0⟩,⟨74040,1241,2142642,870933490707483464,5463,0,0,0,0,0,0⟩,⟨74255,1241,2173514,877131295341342307,5223,0,0,0,0,0,0⟩,⟨74573,1249,2204672,883402171399425267,5342,0,0,0,0,0,0⟩,⟨74793,1249,2236061,889683966133597922,5522,0,0,0,0,0,0⟩,⟨75009,1249,2266878,895926690258721761,5222,0,0,0,0,0,0⟩,⟨69973,850,2296498,900322810358664802,5162,0,0,0,0,0,0⟩,⟨70078,850,2318472,903378790756065938,5192,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx59 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 2 1050000 850 216947642269889956140 :=
  SlopeTrim.PairCard.zero_grade bx168 (by decide) (by decide)
private theorem bx60 : GapPairSpan 7 30 3 917497 1464412 2 :=
  bk0 bx59 (Tilt.agreeTrim (xs:=[⟨68366,1533,1066123,655431906477770670,9462,0,0,0,0,0,0⟩,⟨68566,1485,1126091,667237848039236933,8487,7,83434364327134,58759952193111,0,0,0⟩,⟨68757,1437,1188917,679477399848028492,8162,7,1305939947274336,606744171136410,0,0,0⟩,⟨69220,1437,1246309,691159850748065578,7463,7,1395069963873434,342727282498981,0,0,0⟩,⟨69636,1445,1290457,700196480814517270,7732,7,1228883270723771,94942370918153,0,0,0⟩,⟨69896,1438,1329250,708025156834234315,7509,8,107630118624170,46202563777528,0,0,0⟩,⟨69819,1391,1365862,715182004326695964,7407,8,1324908236303307,383704026763575,0,0,0⟩,⟨70158,1399,1400885,722310264589040221,7312,8,1173034251716564,183000216515352,0,0,0⟩,⟨70405,1399,1432333,728696585900747530,7252,8,1216231397046083,43834511716046,0,0,0⟩,⟨70656,1399,1464411,735115647509875403,7192,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx61 : GapPairSpan 7 30 3 1464412 1760468 2 :=
  bk0 bx59 (Tilt.agreeTrim (xs:=[⟨70920,1399,1498042,741849923717971335,7132,0,0,0,0,0,0⟩,⟨71177,1399,1530781,748478177035467420,6802,9,12169228059120,1953016638470,0,0,0⟩,⟨71404,1399,1559698,754369001226958417,6652,9,52688484422693,2643830582031,0,0,0⟩,⟨71166,1351,1585355,759416838427994213,6592,0,0,0,0,0,0⟩,⟨71454,1359,1613454,765047578616182553,6576,0,0,0,0,0,0⟩,⟨71683,1359,1643548,771040215288773896,6546,0,0,0,0,0,0⟩,⟨71920,1359,1674627,777265366996473706,6516,0,0,0,0,0,0⟩,⟨72156,1359,1705575,783484226992403000,6516,0,0,0,0,0,0⟩,⟨72378,1359,1734687,789390911305899281,6366,0,0,0,0,0,0⟩,⟨72159,1318,1760467,794532231804705614,6035,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx62 : GapPairSpan 7 30 3 1760468 2058487 2 :=
  bk0 bx59 (Tilt.agreeTrim (xs:=[⟨72368,1318,1788726,800142902510637689,6005,0,0,0,0,0,0⟩,⟨72592,1318,1819013,806176294313896127,5975,0,0,0,0,0,0⟩,⟨72825,1318,1850518,812471129368211559,5975,0,0,0,0,0,0⟩,⟨73056,1318,1881752,818777989373642745,5735,0,0,0,0,0,0⟩,⟨73271,1318,1910822,824695362267166715,5525,0,0,0,0,0,0⟩,⟨73468,1318,1937459,830118302418529352,5525,0,0,0,0,0,0⟩,⟨73221,1277,1966663,835750792347250348,5525,0,0,0,0,0,0⟩,⟨73442,1277,1997503,841912647872464823,5315,0,0,0,0,0,0⟩,⟨73663,1277,2028344,848127644076494079,5075,0,0,0,0,0,0⟩,⟨73879,1277,2058486,854205261793252506,5075,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx63 : GapPairSpan 7 30 3 2058487 2318473 2 :=
  bk0 bx59 (Tilt.agreeTrim (xs:=[⟨74184,1285,2087685,860122032640808684,5291,0,0,0,0,0,0⟩,⟨74358,1283,2115175,865706547257609168,5111,0,0,0,0,0,0⟩,⟨74068,1242,2144897,871440412708036418,5120,0,0,0,0,0,0⟩,⟨74285,1242,2176032,877665052245320158,4850,0,0,0,0,0,0⟩,⟨74502,1242,2207167,883932569253087681,4700,0,0,0,0,0,0⟩,⟨74715,1242,2237728,890092516810684033,4730,0,0,0,0,0,0⟩,⟨75028,1250,2267737,896150202357201379,5150,0,0,0,0,0,0⟩,⟨69984,850,2298803,900689514477106151,4801,0,0,0,0,0,0⟩,⟨70078,850,2318472,903426415153188057,4831,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx64 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 3 1050000 850 216947642269889956140 :=
  SlopeTrim.PairCard.zero_grade bx168 (by decide) (by decide)
private theorem bx65 : GapPairSpan 7 30 3 917497 1456424 3 :=
  bk0 bx64 (Tilt.agreeTrim (xs:=[⟨68337,1533,1062752,654723440557106583,10173,0,0,0,0,0,0⟩,⟨68528,1485,1121530,666298032051826252,9228,7,65323288890463,47141493958655,0,0,0⟩,⟨68712,1437,1183308,678355404132779210,8728,7,1286715962494369,625344036307173,0,0,0⟩,⟨69179,1437,1241283,690118383961656527,7974,7,1364291352444102,361322997002169,0,0,0⟩,⟨69537,1437,1285683,699212788957396117,7794,7,1471612397959602,140495466170253,0,0,0⟩,⟨69839,1437,1323138,706821234723848713,7734,8,113487174294339,51362834243023,0,0,0⟩,⟨69801,1396,1358506,713768678901668820,7566,8,1179238198190695,374607318703957,0,0,0⟩,⟨70073,1396,1393230,720771293312724337,7386,8,1226338130779428,227126856183898,0,0,0⟩,⟨70323,1396,1425146,727244992575600629,7236,8,1270056456983226,80594593665756,0,0,0⟩,⟨70568,1396,1456423,733549427305884920,7116,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx66 : GapPairSpan 7 30 3 1456424 1749283 3 :=
  bk0 bx64 (Tilt.agreeTrim (xs:=[⟨70828,1396,1489615,740225707781685302,6691,9,20063942437291,6370782381640,0,0,0⟩,⟨71078,1396,1521531,746668969503134599,6571,9,65382680816285,12800234078111,0,0,0⟩,⟨71304,1396,1550382,752524653684903795,6481,9,106824218656563,9156571171619,0,0,0⟩,⟨71499,1396,1575277,757599183341084447,6421,0,0,0,0,0,0⟩,⟨71330,1355,1602109,762811163318922692,6361,0,0,0,0,0,0⟩,⟨71556,1355,1631833,768723051356066491,6271,0,0,0,0,0,0⟩,⟨71798,1355,1663661,775102140882160871,5881,0,0,0,0,0,0⟩,⟨72032,1355,1694437,781321992337938554,5731,0,0,0,0,0,0⟩,⟨72250,1355,1723109,787127632451662240,5731,0,0,0,0,0,0⟩,⟨72449,1355,1749282,792446906031466968,5701,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx67 : GapPairSpan 7 30 3 1749283 2039439 3 :=
  bk0 bx64 (Tilt.agreeTrim (xs:=[⟨72235,1314,1776273,797702289781487419,5671,0,0,0,0,0,0⟩,⟨72455,1314,1806110,803622203003169579,5611,0,0,0,0,0,0⟩,⟨72679,1314,1836490,809725467478180651,5401,0,0,0,0,0,0⟩,⟨72900,1314,1866462,815775335238972138,5161,0,0,0,0,0,0⟩,⟨73113,1314,1895350,821613424001781796,5131,0,0,0,0,0,0⟩,⟨73314,1314,1922610,827138283855661262,5131,0,0,0,0,0,0⟩,⟨73155,1282,1949640,832473765157900263,4872,0,0,0,0,0,0⟩,⟨73362,1282,1978414,838185603531627591,5082,0,0,0,0,0,0⟩,⟨73579,1282,2008578,844206438382890977,5052,0,0,0,0,0,0⟩,⟨73801,1282,2039438,850385767513767205,5022,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx68 : GapPairSpan 7 30 3 2039439 2318473 3 :=
  bk0 bx64 (Tilt.agreeTrim (xs:=[⟨74022,1282,2070158,856576368908615619,4872,0,0,0,0,0,0⟩,⟨74228,1282,2098793,862409357552459984,4662,0,0,0,0,0,0⟩,⟨73930,1241,2126846,867909027523125857,4644,0,0,0,0,0,0⟩,⟨74139,1241,2156857,873874489176528583,4434,0,0,0,0,0,0⟩,⟨74351,1241,2187299,879984007947548855,4284,0,0,0,0,0,0⟩,⟨74665,1249,2217798,886135634654593307,4500,0,0,0,0,0,0⟩,⟨74879,1249,2248331,892269033336902138,4590,0,0,0,0,0,0⟩,⟨75085,1249,2277722,898226394342030427,4350,0,0,0,0,0,0⟩,⟨70078,850,2318472,903472745469126622,4260,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx69 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 4 1050000 850 216947642269889956140 :=
  SlopeTrim.PairCard.zero_grade bx168 (by decide) (by decide)
private theorem bx70 : GapPairSpan 7 30 3 917497 1456974 4 :=
  bk0 bx69 (Tilt.agreeTrim (xs:=[⟨68377,1529,1070316,656192755067538703,11140,0,0,0,0,0,0⟩,⟨68583,1481,1131304,668118254906579550,10559,7,156439578007181,107064052322221,0,0,0⟩,⟨68815,1441,1192666,680202798665268538,9770,7,1180247525119565,531467967434745,0,0,0⟩,⟨69261,1441,1247742,691433637568939887,9017,7,1247542447525601,299664508193176,0,0,0⟩,⟨69612,1441,1291139,700337768382716795,8486,7,1300325250441856,97078954606619,0,0,0⟩,⟨69905,1441,1327499,707732794838594885,8096,8,6087563494721,2653880810942,0,0,0⟩,⟨69805,1393,1361919,714504128792172323,7706,8,1246450682973865,379730394148478,0,0,0⟩,⟨70069,1393,1395814,721325192162578056,7405,8,1293275392634933,226776084797859,0,0,0⟩,⟨70313,1393,1427035,727653769720409688,7255,8,1336959465931966,75206009996920,0,0,0⟩,⟨70547,1393,1456973,733708282354703794,7015,9,41802894792915,18478689749558,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx71 : GapPairSpan 7 30 3 1456974 1739819 4 :=
  bk0 bx69 (Tilt.agreeTrim (xs:=[⟨70790,1393,1488061,739953624252514671,6745,9,85971754375941,27807735539590,0,0,0⟩,⟨71027,1393,1518382,746082903687930283,6415,9,129301549187558,26867124115929,0,0,0⟩,⟨71245,1393,1546272,751741072750177766,6235,9,169669361171744,17203566055087,0,0,0⟩,⟨71512,1401,1571144,756815091909139816,6264,9,1771002716,11538973,0,0,0⟩,⟨71270,1353,1596642,761777549589617709,5994,0,0,0,0,0,0⟩,⟨71490,1353,1625620,767531534462024004,5844,0,0,0,0,0,0⟩,⟨71718,1353,1655651,773555678397986502,5604,0,0,0,0,0,0⟩,⟨71942,1353,1685155,779507000069993596,5364,0,0,0,0,0,0⟩,⟨72157,1353,1713474,785231842128285390,5274,0,0,0,0,0,0⟩,⟨72357,1353,1739818,790575050719913309,5184,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx72 : GapPairSpan 7 30 3 1739819 2022564 4 :=
  bk0 bx69 (Tilt.agreeTrim (xs:=[⟨72132,1312,1765060,795531347506129571,5124,0,0,0,0,0,0⟩,⟨72337,1312,1792905,801067100142042109,4884,0,0,0,0,0,0⟩,⟨72548,1312,1821565,806808489787792685,4704,0,0,0,0,0,0⟩,⟨72849,1320,1850885,812707201224234853,4890,0,0,0,0,0,0⟩,⟨73067,1320,1880316,818622770036448138,4830,0,0,0,0,0,0⟩,⟨73280,1320,1909073,824429555132217836,4620,0,0,0,0,0,0⟩,⟨73472,1320,1934994,829721115147486966,4470,0,0,0,0,0,0⟩,⟨73237,1281,1962605,835079215491124572,4427,0,0,0,0,0,0⟩,⟨73448,1281,1991958,840924824185507652,4367,0,0,0,0,0,0⟩,⟨73668,1281,2022563,847038985163917047,4307,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx73 : GapPairSpan 7 30 3 2022564 2318473 4 :=
  bk0 bx69 (Tilt.agreeTrim (xs:=[⟨73891,1281,2053586,853264819983568698,4157,0,0,0,0,0,0⟩,⟨74102,1281,2082939,859224197460347628,3977,0,0,0,0,0,0⟩,⟨74298,1281,2110205,864772199629575075,3947,0,0,0,0,0,0⟩,⟨74002,1240,2138945,870347192568469177,3689,0,0,0,0,0,0⟩,⟨74208,1240,2168549,876268835716605866,3629,0,0,0,0,0,0⟩,⟨74520,1248,2198907,882369073744383858,3785,0,0,0,0,0,0⟩,⟨74736,1248,2229750,888553126457241197,3815,0,0,0,0,0,0⟩,⟨74949,1248,2260164,894686474300423936,3605,0,0,0,0,0,0⟩,⟨75147,1248,2288436,900446029663445845,3545,0,0,0,0,0,0⟩,⟨70078,850,2318472,903505988567573704,3545,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx74 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 5 1050000 850 216947642269889956140 :=
  SlopeTrim.PairCard.zero_grade bx168 (by decide) (by decide)
private theorem bx75 : GapPairSpan 7 30 3 917497 1465161 5 :=
  bk0 bx74 (Tilt.agreeTrim (xs:=[⟨68511,1520,1092546,660570756906945194,12480,0,0,0,0,0,0⟩,⟨68837,1481,1161793,674069249306062753,12330,7,166610253601135,94646832029419,0,0,0⟩,⟨69058,1441,1222744,686139572553661556,11180,7,1182853558014302,396922668778557,0,0,0⟩,⟨69454,1441,1271720,696188250825997099,10397,7,1239859323057729,184410533927997,0,0,0⟩,⟨69743,1441,1307454,703664270056525435,9144,7,1296921760275631,16108616834478,0,0,0⟩,⟨70017,1441,1341351,710502513294142878,8934,8,2293154721798,878530611839,0,0,0⟩,⟨69905,1393,1374832,717106721976761851,7986,8,1249647911410826,319147789081739,0,0,0⟩,⟨70155,1393,1406821,723583451225882690,7626,8,1296045163387869,172842937133941,0,0,0⟩,⟨70380,1393,1435607,729434059784891691,7416,8,1337445659711052,31499441158508,0,0,0⟩,⟨70611,1393,1465160,735413583671261752,6607,9,44514037377916,18286917546472,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx76 : GapPairSpan 7 30 3 1465161 1739950 5 :=
  bk0 bx74 (Tilt.agreeTrim (xs:=[⟨70847,1393,1495354,741487520749947023,6247,9,88593039805487,26190885157949,0,0,0⟩,⟨71074,1393,1524395,747354711071580485,6007,9,131037657453697,24222151822028,0,0,0⟩,⟨71281,1393,1550878,752745197943206005,5458,9,170305919806845,14275750281660,0,0,0⟩,⟨71535,1401,1574069,757499297520198624,5090,0,0,0,0,0,0⟩,⟨71290,1353,1599276,762370091910911786,5000,0,0,0,0,0,0⟩,⟨71506,1353,1627727,768020488118658838,4760,0,0,0,0,0,0⟩,⟨71730,1353,1657232,773929870322854621,4640,0,0,0,0,0,0⟩,⟨71951,1353,1686341,779796649095353994,4430,0,0,0,0,0,0⟩,⟨72162,1353,1714133,785417041089561967,4220,0,0,0,0,0,0⟩,⟨72358,1353,1739949,790653405348340435,4070,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx77 : GapPairSpan 7 30 3 1739950 2019782 5 :=
  bk0 bx74 (Tilt.agreeTrim (xs:=[⟨72130,1312,1764789,795529411216255753,3962,0,0,0,0,0,0⟩,⟨72333,1312,1792362,801000131986229518,3812,0,0,0,0,0,0⟩,⟨72542,1312,1820750,806682840928352684,3662,0,0,0,0,0,0⟩,⟨72840,1320,1849670,812513820480600688,3572,0,0,0,0,0,0⟩,⟨73055,1320,1878696,818346642714535081,3482,0,0,0,0,0,0⟩,⟨73266,1320,1907182,824089255705092049,3392,0,0,0,0,0,0⟩,⟨73458,1320,1933104,829372670577788266,3242,0,0,0,0,0,0⟩,⟨73221,1281,1960379,834674468540721794,3152,0,0,0,0,0,0⟩,⟨73430,1281,1989454,840462410350001260,3092,0,0,0,0,0,0⟩,⟨73648,1281,2019781,846518828991945854,3002,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx78 : GapPairSpan 7 30 3 2019782 2318473 5 :=
  bk0 bx74 (Tilt.agreeTrim (xs:=[⟨73870,1281,2050664,852705777935621973,2942,0,0,0,0,0,0⟩,⟨74081,1281,2080017,858657899231053495,2792,0,0,0,0,0,0⟩,⟨74278,1281,2107423,864232649576892121,2732,0,0,0,0,0,0⟩,⟨73981,1240,2135927,869766248686723166,2684,0,0,0,0,0,0⟩,⟨74186,1240,2165388,875655638394270130,2534,0,0,0,0,0,0⟩,⟨74497,1248,2195623,881736898522787905,2570,0,0,0,0,0,0⟩,⟨74712,1248,2226323,887891765406983145,2540,0,0,0,0,0,0⟩,⟨74926,1248,2256880,894039789815463393,2420,0,0,0,0,0,0⟩,⟨75125,1248,2285295,899825937620841634,2360,0,0,0,0,0,0⟩,⟨70078,850,2318472,903526855631010567,2330,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx79 : SlopeTrim.PairCard 30 7 80000 30900 8900 12483 3 0 6 1050000 850 216947642269889956140 :=
  SlopeTrim.PairCard.zero_grade bx168 (by decide) (by decide)
private theorem bx80 : GapPairSpan 7 30 3 917497 1479515 6 :=
  bk0 bx79 (Tilt.agreeTrim (xs:=[⟨68293,1486,1092546,655801512541058983,12480,2,13877663212276099,4610729513066050,0,0,0⟩,⟨69064,1486,1185030,678925003127940235,12480,7,22016377691593,10555337327115,0,0,0⟩,⟨69253,1438,1249462,691448417004594240,12480,7,1244959063024910,290875445145224,0,0,0⟩,⟨69621,1438,1295167,700843637044620070,11745,7,1289065865370118,76431086522856,0,0,0⟩,⟨69909,1438,1330861,708204151120284625,10927,8,30349199940442,12841542272162,0,0,0⟩,⟨69799,1390,1364247,714798978454313132,10270,8,1263466625621137,373693929103505,0,0,0⟩,⟨70049,1390,1396367,721283080726980181,9940,8,1310476396000345,227027797881926,0,0,0⟩,⟨70266,1390,1424189,727025153211182425,9199,8,1392963609564881,93479216840611,0,0,0⟩,⟨70540,1398,1450704,732676415787483580,333,0,0,0,0,0,0⟩,⟨70766,1398,1479514,738429555774727824,93,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx81 : GapPairSpan 7 30 3 1479515 1749385 6 :=
  bk0 bx79 (Tilt.agreeTrim (xs:=[⟨71000,1398,1509345,744409215442983503,0,0,0,0,0,0,0⟩,⟨71222,1398,1537645,750122898162231229,0,9,22260283404357,2989646140354,0,0,0⟩,⟨71417,1398,1562504,755178694052523667,0,9,58416521932362,2305962253403,0,0,0⟩,⟨71159,1350,1585640,759705381847625707,0,0,0,0,0,0,0⟩,⟨71426,1358,1611066,764791059046481995,0,0,0,0,0,0,0⟩,⟨71635,1358,1638493,770259674688604085,0,0,0,0,0,0,0⟩,⟨71854,1358,1667233,776009621194610687,0,0,0,0,0,0,0⟩,⟨72075,1358,1696235,781832379933631825,0,0,0,0,0,0,0⟩,⟨72289,1358,1724319,787497663683330084,0,0,0,0,0,0,0⟩,⟨72480,1358,1749384,792603681440474855,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx82 : GapPairSpan 7 30 3 1749385 2033648 6 :=
  bk0 bx79 (Tilt.agreeTrim (xs:=[⟨72266,1318,1774934,797590725128460814,0,0,0,0,0,0,0⟩,⟨72471,1318,1802653,803103904798792998,0,0,0,0,0,0,0⟩,⟨72687,1318,1831858,808931763030828795,0,0,0,0,0,0,0⟩,⟨72910,1318,1862011,814968657557950642,0,0,0,0,0,0,0⟩,⟨73128,1318,1891487,820912603618458324,0,0,0,0,0,0,0⟩,⟨73329,1318,1918664,826436739741781307,0,0,0,0,0,0,0⟩,⟨73064,1277,1944754,831563523972732638,0,0,0,0,0,0,0⟩,⟨73270,1277,1973501,837258189398168075,0,0,0,0,0,0,0⟩,⟨73486,1277,2003644,843270826468312337,0,0,0,0,0,0,0⟩,⟨73701,1277,2033647,849306845499395906,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx83 : GapPairSpan 7 30 3 2033648 2318473 6 :=
  bk0 bx79 (Tilt.agreeTrim (xs:=[⟨73911,1277,2062952,855220961942437483,0,0,0,0,0,0,0⟩,⟨74112,1277,2091001,860898601166814776,0,0,0,0,0,0,0⟩,⟨73915,1245,2117720,866195605279714623,0,0,0,0,0,0,0⟩,⟨74116,1245,2146489,871905005645671009,0,0,0,0,0,0,0⟩,⟨74328,1245,2176834,877944511720281101,0,0,0,0,0,0,0⟩,⟨74549,1245,2208466,884259561672605664,0,0,0,0,0,0,0⟩,⟨74764,1245,2239240,890476248127179152,0,0,0,0,0,0,0⟩,⟨74969,1245,2268582,896426598051852584,0,0,0,0,0,0,0⟩,⟨69993,850,2300689,901053407770231154,0,0,0,0,0,0,0⟩,⟨70078,850,2318472,903531015336335881,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
theorem plan_pairlin6_7_30 : GapPairPlan 7 30:=by
  intro r hr g hg
  rcases hr with rfl|rfl
  · interval_cases g
    · exact (bk1 (bk1 bx1 (bk1 bx2 bx3)) (bk1 bx4 (bk1 bx5 bx6)))
    · exact (bk1 (bk1 bx8 (bk1 bx9 bx10)) (bk1 bx11 (bk1 bx12 bx13)))
    · exact (bk1 (bk1 bx15 (bk1 bx16 bx17)) (bk1 bx18 (bk1 bx19 bx20)))
    · exact (bk1 (bk1 bx22 (bk1 bx23 bx24)) (bk1 bx25 (bk1 bx26 bx27)))
    · exact (bk1 (bk1 bx29 (bk1 bx30 bx31)) (bk1 bx32 (bk1 bx33 bx34)))
    · exact (bk1 (bk1 bx36 (bk1 bx37 bx38)) (bk1 bx39 (bk1 bx40 bx41)))
    · exact (bk1 (bk1 bx43 (bk1 bx44 bx45)) (bk1 bx46 (bk1 bx47 bx48)))
  · interval_cases g
    · exact (bk1 (bk1 bx50 bx51) (bk1 bx52 bx53))
    · exact (bk1 (bk1 bx55 bx56) (bk1 bx57 bx58))
    · exact (bk1 (bk1 bx60 bx61) (bk1 bx62 bx63))
    · exact (bk1 (bk1 bx65 bx66) (bk1 bx67 bx68))
    · exact (bk1 (bk1 bx70 bx71) (bk1 bx72 bx73))
    · exact (bk1 (bk1 bx75 bx76) (bk1 bx77 bx78))
    · exact (bk1 (bk1 bx80 bx81) (bk1 bx82 bx83))
private def pc7113bx169 : List Node := [⟨1,3076551⟩,⟨561,3114897⟩,⟨1123,3254433⟩,⟨1685,3482826⟩,⟨2247,3784046⟩,⟨2809,4142207⟩,⟨3370,4543004⟩,⟨3932,4977248⟩,⟨4494,5436284⟩,⟨5056,5914238⟩,⟨5618,6406802⟩,⟨6180,6910800⟩,⟨6741,7422945⟩,⟨7303,7943282⟩,⟨7865,8469542⟩,⟨8427,9000674⟩,⟨8989,9535853⟩,⟨9550,10073466⟩,⟨10112,10614909⟩,⟨10674,11158802⟩,⟨11236,11704802⟩,⟨11798,12252624⟩,⟨12360,12802033⟩,⟨12921,13351849⟩,⟨13483,13903868⟩,⟨14045,14456969⟩,⟨14607,15011032⟩,⟨15169,15565953⟩,⟨15730,16120654⟩,⟨16292,16677035⟩,⟨16854,17234042⟩,⟨17416,17791614⟩,⟨17978,18349700⟩,⟨18540,18908254⟩,⟨19101,19466241⟩,⟨19663,20025614⟩,⟨20225,20590760⟩,⟨20787,21156645⟩,⟨21349,21722533⟩,⟨21910,22287417⟩,⟨22472,22853309⟩,⟨23034,23419204⟩,⟨23596,23985101⟩,⟨24158,24551000⟩,⟨24720,25116900⟩,⟨25281,25681795⟩,⟨25843,26247698⟩,⟨26405,26813603⟩,⟨26967,27379509⟩,⟨27529,27945416⟩,⟨28090,28510318⟩,⟨28652,29076227⟩,⟨29214,29642137⟩,⟨29776,30208048⟩,⟨30338,30773961⟩,⟨30900,31339873⟩]
theorem bx169 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 0 1050000 850 218220447510548150876:=by
  have hp : Affine.ClipLin.linearPage 31 7 6 80000 30900 1050000 850 49666 0 3037896 pc7113bx169=true:=by decide +kernel
  exact SlopeTrim.pairCard hp (by decide) (by decide) (by decide) (by decide) (PairCalc.enough (by decide +kernel))
private theorem bx85 : GapPairSpan 7 31 2 917497 1312883 0 :=
  bk0 bx169 (Tilt.agreeTrim (xs:=[⟨68102,1575,1006507,639670323371613317,7811,6,198998133056055,48247239466261,0,0,0⟩,⟨68038,1527,1032180,644617920608996353,8583,6,1359127358658767,196415637418475,0,0,0⟩,⟨67509,1414,1051665,648349762155627816,8553,7,3883145738334151,3837240172526436,0,0,0⟩,⟨68084,1470,1079498,654100746448491767,8396,7,1346265572184428,1187411329177497,0,0,0⟩,⟨68409,1470,1119010,662028872346331295,8156,7,1390422046547690,1016784310620087,0,0,0⟩,⟨68792,1470,1165386,671512799623995086,7577,7,1468732633884330,814217000147271,0,0,0⟩,⟨69236,1478,1212392,681106762679864256,7848,7,1311930460997510,492043987519657,0,0,0⟩,⟨69583,1478,1254278,689717584078882911,7848,7,1365999238093719,294060016647738,0,0,0⟩,⟨69862,1478,1287921,696728547614685717,7637,7,1405056045868665,122145928303913,0,0,0⟩,⟨70069,1478,1312882,701951072504234814,7547,8,31530155823299,15503713819379,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx86 : GapPairSpan 7 31 2 1312883 1557530 0 :=
  bk0 bx169 (Tilt.agreeTrim (xs:=[⟨69912,1430,1338939,707102734089229930,7487,8,1248846115958072,489936188725891,0,0,0⟩,⟨70128,1430,1365859,712589811133626330,7457,8,1287946704434115,373014410759150,0,0,0⟩,⟨70340,1430,1392280,718007633028403263,7397,8,1325927514567870,250376655191895,0,0,0⟩,⟨70538,1430,1416874,723082570711150952,7397,8,1362792265717283,129482524727708,0,0,0⟩,⟨70714,1430,1438783,727613625686027031,7397,8,1395735410500347,15962275545807,0,0,0⟩,⟨70901,1430,1462197,732402741582010161,7059,9,21781111256501,11873241491099,0,0,0⟩,⟨71096,1430,1486500,737360290716147563,6999,9,57679504097842,26094659683180,0,0,0⟩,⟨71289,1430,1510553,742285331037453681,6969,9,94062739400385,33924001965067,0,0,0⟩,⟨71051,1382,1533930,746922000208898971,6969,9,1353401359474171,367416996568065,0,0,0⟩,⟨71234,1382,1557529,751744168671726143,6939,9,1392024145734561,252587938461898,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx87 : GapPairSpan 7 31 2 1557530 1789381 0 :=
  bk0 bx169 (Tilt.agreeTrim (xs:=[⟨71479,1390,1579630,756340545812070315,6914,9,1224036995648631,118909172558548,0,0,0⟩,⟨71639,1390,1600225,760571187683476066,6914,9,1258128147456555,23377770257037,0,0,0⟩,⟨71737,1382,1622393,765071260840191761,6698,10,100774807067340,61910554328055,0,0,0⟩,⟨71921,1382,1646120,769894251383572543,6608,10,139258471017922,72948353729938,0,0,0⟩,⟨72111,1382,1670622,774892424364189927,6548,10,179867472247279,77408937393163,0,0,0⟩,⟨72379,1390,1695103,779927272271073528,6518,10,11327280225076,3817054570169,0,0,0⟩,⟨72093,1342,1719397,784741072072091180,6518,10,1314250209955713,321077446732306,0,0,0⟩,⟨72275,1342,1743566,789687693490481900,6488,10,1357460929879200,206479633781445,0,0,0⟩,⟨72450,1342,1766805,794542887410832704,5861,10,1392826075186238,88385245364086,0,0,0⟩,⟨72620,1342,1789380,799132751749682574,6251,11,48176021558468,31683879168571,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx88 : GapPairSpan 7 31 2 1789381 2037681 0 :=
  bk0 bx169 (Tilt.agreeTrim (xs:=[⟨72802,1342,1813549,804028252720833672,6221,11,91619996317383,51808510414532,0,0,0⟩,⟨72991,1342,1838647,809138796859011835,6161,11,136664527876662,64195480228990,0,0,0⟩,⟨73181,1342,1863878,814292421952328205,6161,11,183153790086973,68404598130245,0,0,0⟩,⟨72924,1301,1888858,819274166005143716,6131,11,1337978440888474,372213042374545,0,0,0⟩,⟨73107,1301,1913924,824417790279541825,5951,11,1390560065235171,253876513374920,0,0,0⟩,⟨73373,1309,1938144,829412496566140800,6084,11,1216036675556767,109661510506294,0,0,0⟩,⟨73451,1301,1961044,834121594888354022,5988,12,97204237475689,66405195862183,0,0,0⟩,⟨73630,1301,1985563,839090524277362353,5868,12,143095018942873,84371496593113,0,0,0⟩,⟨73911,1309,2011404,844337534245853258,6024,0,0,0,0,0,0⟩,⟨74104,1309,2037680,849718761485888405,5814,12,22029479063930,8609298977437,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx89 : GapPairSpan 7 31 2 2037681 2318473 0 :=
  bk0 bx169 (Tilt.agreeTrim (xs:=[⟨73808,1268,2063443,854867504020271962,5784,12,1213192649919311,354895318447350,0,0,0⟩,⟨73993,1268,2089359,860178483837996203,5754,12,1265767551000192,245139132677950,0,0,0⟩,⟨74174,1268,2114880,865395436367177036,5754,12,1317895574812586,126931104556534,0,0,0⟩,⟨74349,1268,2139474,870464759206824886,5724,12,1368277896928387,3413596132626,0,0,0⟩,⟨74534,1268,2165474,875743895432668000,5574,13,48083127877624,28063287349779,0,0,0⟩,⟨74725,1268,2192317,881206348378637533,5514,13,102413758577118,49285918095765,0,0,0⟩,⟨74917,1268,2219300,886720150253851271,5484,13,157805002636262,59699393163465,0,0,0⟩,⟨69853,859,2247075,890832019572613508,5532,13,11897653755892109,3240420475805011,0,0,0⟩,⟨69907,850,2282566,897353899713507500,5442,13,12231317492945059,1675329917532673,0,0,0⟩,⟨70078,850,2318472,903991148202518147,5412,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx90 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 1 1050000 850 218220447510548150876 :=
  SlopeTrim.PairCard.zero_grade bx169 (by decide) (by decide)
private theorem bx91 : GapPairSpan 7 31 2 917497 1299628 1 :=
  bk0 bx90 (Tilt.agreeTrim (xs:=[⟨68077,1575,1003748,639040140019167390,8535,6,196380879738173,49679544146410,0,0,0⟩,⟨68001,1527,1027803,643748707099818195,8933,6,1342355499422545,216405051273712,0,0,0⟩,⟨68172,1527,1047852,647852199944627985,8903,6,1362824390516084,115474912117550,0,0,0⟩,⟨67983,1464,1071842,652580602634425098,8649,7,1530723522081871,1394809212771043,0,0,0⟩,⟨68328,1473,1106778,659623060097211907,8455,7,1292963863686391,1005846811864063,0,0,0⟩,⟨68692,1473,1150889,668524001081378506,8275,7,1345677019742865,820417201890275,0,0,0⟩,⟨69085,1473,1198439,678227354008713638,8035,7,1402427047608938,600631283043300,0,0,0⟩,⟨69434,1473,1240665,687013178499154262,7397,7,1487971764692607,397586754829001,0,0,0⟩,⟨69770,1481,1274114,693915853304735686,7975,7,1306791199319953,182431528970005,0,0,0⟩,⟨69982,1481,1299627,699218489349545107,8005,7,1340469974302282,56672778034943,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx92 : GapPairSpan 7 31 2 1299628 1531280 1 :=
  bk0 bx90 (Tilt.agreeTrim (xs:=[⟨69749,1425,1323414,703975132854406104,7595,8,1338426647240228,604345500770126,0,0,0⟩,⟨69955,1425,1349178,709209197408326637,7535,8,1375632103140854,485945356930360,0,0,0⟩,⟨70164,1425,1375212,714625284949075788,6914,8,1409563291298355,357945322946320,0,0,0⟩,⟨70422,1433,1399467,719601691147080080,7082,8,1245264000717571,201004413323834,0,0,0⟩,⟨70600,1433,1421605,724121520539858414,7382,8,1282891217376712,98738148505373,0,0,0⟩,⟨70691,1425,1441226,728185366728518498,7166,9,107555942182920,67234772665081,0,0,0⟩,⟨70864,1425,1462863,732583793989879847,7046,9,138790261695666,75304242293394,0,0,0⟩,⟨71115,1433,1485633,737223258101791998,7202,0,0,0,0,0,0⟩,⟨71301,1433,1508787,741975687483768949,6962,9,4834112079812,1776002885034,0,0,0⟩,⟨71057,1385,1531279,746446198542960691,6902,9,1261909364804903,355340437247480,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx93 : GapPairSpan 7 31 2 1531280 1758937 1 :=
  bk0 bx90 (Tilt.agreeTrim (xs:=[⟨71233,1385,1553926,751074496204788999,6872,9,1298921721745818,253546998984273,0,0,0⟩,⟨71404,1385,1575930,755590125919784202,6842,9,1335081289341086,148540423907936,0,0,0⟩,⟨71565,1385,1596647,759858746733556745,6812,9,1369270007575912,44132088829074,0,0,0⟩,⟨71732,1385,1618135,764255393848329044,6632,10,5851962969420,3690180735244,0,0,0⟩,⟨71912,1385,1641297,768965366355865920,6512,10,43166406340257,23406229005520,0,0,0⟩,⟨72098,1385,1665230,773846029991385447,6452,10,82843432003484,37357033146407,0,0,0⟩,⟨72283,1385,1689035,778718594655475020,6422,10,122977011715820,44287280239227,0,0,0⟩,⟨72061,1344,1712527,783400761509524351,6392,10,1240111194984666,335464497260847,0,0,0⟩,⟨72239,1344,1736007,788226867087761690,6362,10,1282253701213779,232014235724156,0,0,0⟩,⟨72411,1344,1758936,792911347838506872,6332,10,1323209737510625,123687482482758,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx94 : GapPairSpan 7 31 2 1758937 1999067 1 :=
  bk0 bx90 (Tilt.agreeTrim (xs:=[⟨72575,1344,1780682,797395631134207968,6302,10,1362470494755027,14334463594567,0,0,0⟩,⟨72751,1344,1804020,802133108643846088,6182,11,13304394375215,8006875893445,0,0,0⟩,⟨72935,1344,1828418,807103948018308692,6032,11,56068330592050,28524814520795,0,0,0⟩,⟨73122,1344,1853213,812168344065203722,5972,11,100886078913760,41783532996161,0,0,0⟩,⟨73220,1336,1877657,817155863317865010,5942,11,362036081484973,116184270580621,0,0,0⟩,⟨73055,1304,1902230,822082900461515803,5942,11,1274568907252230,289557177362439,0,0,0⟩,⟨73233,1304,1926635,827069976915498938,5882,11,1321046583454955,177129617164070,0,0,0⟩,⟨73406,1304,1950278,831931068797420037,5882,11,1367076883395537,60003611070057,0,0,0⟩,⟨73580,1304,1974057,836805041986325559,5702,12,30621368838778,19398961427401,0,0,0⟩,⟨73763,1304,1999066,841880875811101094,5642,12,78517340565349,42250873927418,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx95 : GapPairSpan 7 31 2 1999067 2259314 1 :=
  bk0 bx90 (Tilt.agreeTrim (xs:=[⟨73951,1304,2024759,847116095876754202,5612,12,128394069751048,56505948765215,0,0,0⟩,⟨74138,1304,2050314,852347473389275670,5582,12,178388872861029,61118386181413,0,0,0⟩,⟨73837,1263,2075884,857473638077040170,5144,12,1368752584043718,335442127263277,0,0,0⟩,⟨74124,1272,2101081,862636259315567601,5522,12,1171003676487514,174423906539184,0,0,0⟩,⟨74298,1272,2125458,867653494998789067,5492,12,1220734145142719,68314246785139,0,0,0⟩,⟨74472,1272,2149835,872642150352557979,5492,0,0,0,0,0,0⟩,⟨74656,1272,2175613,877858344488666646,5492,0,0,0,0,0,0⟩,⟨74847,1272,2202372,883311818928190243,5252,13,2252187418130,997463070849,0,0,0⟩,⟨75037,1272,2228990,888765876956598998,5222,13,57011693632902,19460755804669,0,0,0⟩,⟨69796,850,2259313,893110513569481682,5240,13,12176758991840149,2747973957818112,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx96 : GapPairSpan 7 31 2 2259314 2318473 1 :=
  bk0 bx90 (Tilt.agreeTrim (xs:=[⟨69980,850,2297884,900232503547134948,5150,13,12260656456366676,962915020460804,0,0,0⟩,⟨70078,850,2318472,904033858387311754,5210,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx97 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 2 1050000 850 218220447510548150876 :=
  SlopeTrim.PairCard.zero_grade bx169 (by decide) (by decide)
private theorem bx98 : GapPairSpan 7 31 2 917497 1289310 2 :=
  bk0 bx97 (Tilt.agreeTrim (xs:=[⟨68059,1575,1001711,638512093606392627,9708,6,194087735720699,50607601164691,0,0,0⟩,⟨67973,1527,1024625,643071157080141254,9497,6,1325315141232097,229724863824635,0,0,0⟩,⟨68137,1527,1043727,647012910201236912,9407,6,1344101420273991,135038753912948,0,0,0⟩,⟨67912,1463,1064053,651007630991746720,9154,7,1540048928597864,1449065584492352,0,0,0⟩,⟨68215,1471,1094631,657180221124691418,8962,7,1313612953912217,1082779592393485,0,0,0⟩,⟨68550,1471,1135312,665376904713160686,8662,7,1361258856344495,910805057087370,0,0,0⟩,⟨68929,1471,1181231,674776496202507104,8004,7,1419052403041425,700902885793306,0,0,0⟩,⟨69282,1471,1223999,683583954506249654,7764,7,1525053744010903,504451504504888,0,0,0⟩,⟨69643,1479,1260567,691136578258233072,8113,7,1323786986582111,253214457962748,0,0,0⟩,⟨69881,1479,1289309,697092402208713610,8083,7,1360680968306782,111083730326589,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx99 : GapPairSpan 7 31 2 1289310 1511243 2 :=
  bk0 bx97 (Tilt.agreeTrim (xs:=[⟨70008,1472,1311037,701642280249506116,7733,8,152512153883758,76065250577461,0,0,0⟩,⟨69833,1424,1334889,706344883028207870,7643,8,1367613142469340,557658783053713,0,0,0⟩,⟨70034,1424,1360045,711511357682930366,7215,8,1400505091217447,436674820464131,0,0,0⟩,⟨70291,1432,1384173,716502021635939305,7089,8,1236845818770226,271805625639782,0,0,0⟩,⟨70474,1432,1406872,721144498352219320,7389,8,1273960919359260,169649893699311,0,0,0⟩,⟨70638,1432,1427359,725359414590068997,7359,8,1304113474919720,71746538296860,0,0,0⟩,⟨70724,1424,1446401,729274493244607192,7203,9,130211275230694,78826440134944,0,0,0⟩,⟨70958,1432,1467185,733520467099558147,7119,0,0,0,0,0,0⟩,⟨71136,1432,1489337,738006762543157129,7239,0,0,0,0,0,0⟩,⟨71312,1432,1511242,742524228096075742,6939,9,23746929298922,8501984796222,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx100 : GapPairSpan 7 31 2 1511243 1730815 2 :=
  bk0 bx97 (Tilt.agreeTrim (xs:=[⟨71061,1384,1532934,746833519444997382,6819,9,1279854828125401,352313553265324,0,0,0⟩,⟨71231,1384,1554825,751310725719632988,6759,9,1315520976921712,252275676844907,0,0,0⟩,⟨71396,1384,1576072,755673851957849794,6699,9,1350305696958346,149502840227199,0,0,0⟩,⟨71552,1384,1596159,759811779389844623,6669,9,1383618660136250,47170257437277,0,0,0⟩,⟨71711,1384,1616634,764012357837254955,6429,10,19201801374665,12218382568749,0,0,0⟩,⟨71883,1384,1638782,768506192989741313,6369,10,55851245313066,30820195940008,0,0,0⟩,⟨72062,1384,1661831,773202495026233922,6309,10,94286670241764,43739729619715,0,0,0⟩,⟨72241,1384,1684881,777919018623114279,6249,10,132987807013861,49999791227261,0,0,0⟩,⟨71995,1341,1707690,782458669711960922,6219,10,1301516767967863,376090603536856,0,0,0⟩,⟨72169,1341,1730814,787182618167731065,6159,10,1342740104697215,269558108328993,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx101 : GapPairSpan 7 31 2 1730815 1960797 2 :=
  bk0 bx97 (Tilt.agreeTrim (xs:=[⟨72340,1341,1753539,791844595412340827,6099,10,1383492740064992,157805696184857,0,0,0⟩,⟨72497,1341,1774403,796213255605943383,5554,10,1446783001612253,49875556890754,0,0,0⟩,⟨72661,1341,1796198,800617837555488702,5824,11,70513620984869,44540666368105,0,0,0⟩,⟨72836,1341,1819454,805330204648256878,5824,11,112862033497537,61277974043672,0,0,0⟩,⟨73017,1341,1843508,810230632012612353,5764,11,156527545067268,70623214417938,0,0,0⟩,⟨73198,1341,1867562,815152612587048515,5704,11,200521898419470,72073266269223,0,0,0⟩,⟨72933,1300,1891579,819932851429970817,5674,11,1354576045440075,362770123558503,0,0,0⟩,⟨73195,1308,1915426,824858261409103986,5462,11,1182595971090318,209132324324817,0,0,0⟩,⟨73366,1308,1938686,829631371667447899,5612,11,1228671027514276,108260510992144,0,0,0⟩,⟨73528,1308,1960796,834186284730568951,5582,11,1271452125938961,4792002488814,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx102 : GapPairSpan 7 31 2 1960797 2211338 2 :=
  bk0 bx97 (Tilt.agreeTrim (xs:=[⟨73610,1300,1984384,838949371756432928,5396,12,154475146918970,91776188971512,0,0,0⟩,⟨73885,1308,2009435,844035151693749273,5552,0,0,0,0,0,0⟩,⟨74072,1308,2034913,849249152600745063,5312,12,30414566881530,12207293145905,0,0,0⟩,⟨74279,1310,2059890,854386236274045560,5252,12,23517092944031,7198198332378,0,0,0⟩,⟨73974,1269,2085068,859394092189973573,5222,12,1215717893648799,255346020600520,0,0,0⟩,⟨74151,1269,2109925,864491628328256592,5192,12,1266398301434649,145908462136195,0,0,0⟩,⟨74322,1269,2133878,869437221926347507,5162,12,1315665812114333,31367917349680,0,0,0⟩,⟨74500,1269,2158957,874507462517433255,5162,0,0,0,0,0,0⟩,⟨74685,1269,2184936,879796279183112338,4952,13,46639583100069,23758176303294,0,0,0⟩,⟨74873,1269,2211337,885186735812270601,4892,13,100688045474137,41149954802977,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx103 : GapPairSpan 7 31 2 2211338 2318473 2 :=
  bk0 bx97 (Tilt.agreeTrim (xs:=[⟨74956,1261,2237384,890498529320738473,4892,13,383688777742478,118684980810478,0,0,0⟩,⟨69846,850,2269883,895093277999831434,4862,13,12196058828981018,2260567865148005,0,0,0⟩,⟨70043,850,2311017,902721366833244662,4772,13,12286124024588395,349399774945474,0,0,0⟩,⟨70078,850,2318472,904080997366354493,4862,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx104 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 3 1050000 850 218220447510548150876 :=
  SlopeTrim.PairCard.zero_grade bx169 (by decide) (by decide)
private theorem bx105 : GapPairSpan 7 31 2 917497 1284184 3 :=
  bk0 bx104 (Tilt.agreeTrim (xs:=[⟨68053,1575,1001032,638312008832258252,10673,6,175519408263456,46220610775920,0,0,0⟩,⟨67971,1527,1024333,642980821800507453,10348,6,1305695069935260,227778401348912,0,0,0⟩,⟨68132,1527,1043137,646854554343477228,10228,6,1323847574060045,135983442789897,0,0,0⟩,⟨67646,1422,1062732,650592436874906776,9993,7,3470911259456693,3283346680822570,0,0,0⟩,⟨68187,1470,1092106,656631190043988606,9662,7,1319627565131954,1100448090546057,0,0,0⟩,⟨68512,1470,1131406,664594702686055222,9271,7,1364690385489121,933435229796376,0,0,0⟩,⟨68879,1470,1176004,673707773317230342,8535,7,1430799394786446,735234311195766,0,0,0⟩,⟨69285,1478,1218255,682419028227240322,8583,7,1280144329367434,451491332899727,0,0,0⟩,⟨69589,1478,1255002,689997702238063746,8373,7,1326034991175993,281794575837830,0,0,0⟩,⟨69831,1478,1284183,696061801077967381,8253,7,1363152620139840,137940786569402,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx106 : GapPairSpan 7 31 2 1284184 1498715 3 :=
  bk0 bx104 (Tilt.agreeTrim (xs:=[⟨70011,1478,1305888,700594141297690071,8163,7,1390892409225013,25584728993541,0,0,0⟩,⟨69764,1422,1328146,705014988889759847,7820,8,1394847436543982,604642823988629,0,0,0⟩,⟨70013,1430,1351527,709811365818566774,7614,8,1230693043668707,423717384198285,0,0,0⟩,⟨70202,1430,1375082,714629904034324818,7524,8,1264991529201057,321860008263325,0,0,0⟩,⟨70384,1430,1397745,719290551284621615,7434,8,1298171603228929,218072070006519,0,0,0⟩,⟨70551,1430,1418577,723585577712308881,7344,8,1328720036174332,117613295438343,0,0,0⟩,⟨70699,1430,1437022,727406942742728980,7254,8,1355864182083394,24614553995265,0,0,0⟩,⟨70855,1430,1456464,731367736357673552,7194,0,0,0,0,0,0⟩,⟨71024,1430,1477527,735674292880382731,6896,9,12719338303153,6189702102641,0,0,0⟩,⟨71194,1430,1498714,740009907808242823,6806,9,44633037049412,18112761487543,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx107 : GapPairSpan 7 31 2 1498715 1706473 3 :=
  bk0 bx104 (Tilt.agreeTrim (xs:=[⟨71130,1404,1519194,744145999741022771,6716,9,738078526393886,241861044213438,0,0,0⟩,⟨71083,1380,1540352,748392438261668247,6626,9,1383976393965606,341812773326527,0,0,0⟩,⟨71315,1388,1560997,752674079996522929,6336,9,1212400109612036,203955201850056,0,0,0⟩,⟨71469,1388,1580770,756723700514133317,6486,9,1245964538324798,115620931088596,0,0,0⟩,⟨71612,1388,1599131,760514838752128593,6426,9,1276230673708770,29040206789675,0,0,0⟩,⟨71688,1380,1618483,764443900015282623,6210,10,117940235735552,74215192665975,0,0,0⟩,⟨71851,1380,1639533,768714018483052544,6120,10,153004443252325,83993570003938,0,0,0⟩,⟨72100,1388,1661789,773245476068092294,6276,0,0,0,0,0,0⟩,⟨72275,1388,1684258,777856657649508554,5976,10,18583110833921,7030907053870,0,0,0⟩,⟨71976,1340,1706472,782265659611503220,5916,10,1317485804363794,386826505242433,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx108 : GapPairSpan 7 31 2 1706473 1932321 3 :=
  bk0 bx104 (Tilt.agreeTrim (xs:=[⟨72146,1340,1729046,786881214660823144,5856,10,1358013526263072,281783247938360,0,0,0⟩,⟨72311,1340,1751025,791406788950120708,5526,10,1405533252244902,173798982130121,0,0,0⟩,⟨72547,1348,1771560,795664253730853610,5645,10,1223285561303249,55437593339090,0,0,0⟩,⟨72623,1340,1792519,799922597932335204,5549,11,84044587534987,54267147480428,0,0,0⟩,⟨72792,1340,1814994,804476764846292505,5489,11,124713088723405,69834267783007,0,0,0⟩,⟨72968,1340,1838401,809241321823891169,5399,11,167240309183117,78714794418108,0,0,0⟩,⟨73232,1348,1862121,814092716859761850,5585,0,0,0,0,0,0⟩,⟨72976,1308,1885589,818793270772875134,5295,11,1120158996914380,325586375312390,0,0,0⟩,⟨73062,1300,1909263,823612649485789893,5049,11,1386066702274525,277700841026917,0,0,0⟩,⟨73319,1308,1932320,828372542661368368,5132,11,1209583878604018,135952680203204,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx109 : GapPairSpan 7 31 2 1932321 2174252 3 :=
  bk0 bx104 (Tilt.agreeTrim (xs:=[⟨73481,1308,1954392,832918140362475908,5162,11,1252599382462204,35321100750582,0,0,0⟩,⟨73557,1300,1977119,837527974991533690,4976,12,134589336508631,83691685313932,0,0,0⟩,⟨73825,1308,2001260,842435265114220705,5096,0,0,0,0,0,0⟩,⟨74009,1308,2026329,847541297846550166,4886,12,7992192908220,3469480746317,0,0,0⟩,⟨74191,1308,2051126,852624595185818773,4826,12,56434738105743,19160478824185,0,0,0⟩,⟨73885,1267,2075937,857561593847896883,4796,12,1247589665617315,305496323492588,0,0,0⟩,⟨74061,1267,2100692,862628896507907443,4736,12,1297978908588129,195263276058507,0,0,0⟩,⟨74233,1267,2124883,867600743004546523,4706,12,1347625570501238,78371245659986,0,0,0⟩,⟨74404,1267,2148935,872528333564395006,4646,13,26028534999967,16833495095403,0,0,0⟩,⟨74584,1267,2174251,877665474845467195,4496,13,77224988401763,42486057480967,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx110 : GapPairSpan 7 31 2 2174252 2318473 3 :=
  bk0 bx104 (Tilt.agreeTrim (xs:=[⟨74768,1267,2200131,882934497217577313,4466,13,130320694174963,58831334187924,0,0,0⟩,⟨74952,1267,2226011,888228940536262561,4406,13,183733999597623,64804951998885,0,0,0⟩,⟨69776,850,2255191,892433123342912492,4406,13,12161372293096367,2935729217832302,0,0,0⟩,⟨69954,850,2292316,899306654388098550,4316,13,12242762576607917,1221548835577990,0,0,0⟩,⟨70078,850,2318472,904126959710218488,4316,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx111 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 4 1050000 850 218220447510548150876 :=
  SlopeTrim.PairCard.zero_grade bx169 (by decide) (by decide)
private theorem bx112 : GapPairSpan 7 31 2 917497 1324888 4 :=
  bk0 bx111 (Tilt.agreeTrim (xs:=[⟨68393,1572,1041514,646568760465863416,11437,4,4519233075278756,121641954723994,0,0,0⟩,⟨67878,1460,1062111,650495117461913469,11202,7,1651412581390292,1566083970340901,0,0,0⟩,⟨68186,1469,1092758,656659301374204000,10918,7,1332692160233111,1108028113201625,0,0,0⟩,⟨68516,1469,1132796,664761099274180852,10475,7,1373333873364653,932065287574000,0,0,0⟩,⟨68878,1469,1176715,673823286251303966,9373,7,1451527851803431,741948984155276,0,0,0⟩,⟨69278,1477,1218356,682414721127526997,9186,7,1284720872469350,452610441040170,0,0,0⟩,⟨69576,1477,1254314,689853653064747068,8916,7,1331404688606798,286429972910571,0,0,0⟩,⟨69812,1477,1282792,695791158957152787,8616,7,1368489477054108,145742375260912,0,0,0⟩,⟨69988,1477,1304029,700244260798331060,8346,7,1396152924627224,35582342870462,0,0,0⟩,⟨69730,1421,1324887,704389522948935407,7973,8,1402423609914044,625362035588425,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx113 : GapPairSpan 7 31 2 1324888 1527452 4 :=
  bk0 bx111 (Tilt.agreeTrim (xs:=[⟨69969,1429,1347017,708918411979051241,7883,8,1235867393824403,446761084397795,0,0,0⟩,⟨70150,1429,1369591,713545635050370727,7643,8,1269052876265026,349475582647599,0,0,0⟩,⟨70326,1429,1391541,718057879110906445,7463,8,1301498214615420,249432641228785,0,0,0⟩,⟨70491,1429,1412015,722305031051130687,7283,8,1332016626620760,151248195297216,0,0,0⟩,⟨70638,1429,1430453,726099669006687033,7163,8,1359381764910584,58742815524700,0,0,0⟩,⟨70779,1429,1448038,729718258063123913,7043,0,0,0,0,0,0⟩,⟨70935,1429,1467493,733681196931912794,6803,9,12867223756427,6754183160994,0,0,0⟩,⟨71096,1429,1487573,737784811449337092,6653,9,43296285150959,19410359648880,0,0,0⟩,⟨71255,1429,1507402,741850404476239992,6533,9,73583800455787,27422698218260,0,0,0⟩,⟨70992,1381,1527451,745825211426521487,6413,9,1328387740535490,393458046393883,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx114 : GapPairSpan 7 31 2 1527452 1730545 4 :=
  bk0 bx111 (Tilt.agreeTrim (xs:=[⟨71151,1381,1547854,750018609948697798,6263,9,1362180058865530,297446864813158,0,0,0⟩,⟨71307,1381,1568110,754153893757655014,6053,9,1396061599101877,196970879762199,0,0,0⟩,⟨71523,1389,1586527,757983991549842205,6052,9,1221294609982577,86510542346063,0,0,0⟩,⟨71584,1381,1603857,761543624842379279,5884,10,59863890717808,41010044428924,0,0,0⟩,⟨71733,1381,1623085,765432809777177461,5794,10,91964345495349,56255121696116,0,0,0⟩,⟨71893,1381,1643732,769625947458379460,5674,10,126593414187786,67467165791882,0,0,0⟩,⟨72060,1381,1665283,774017671578878497,5584,10,163022967817787,73479861482415,0,0,0⟩,⟨72227,1381,1686834,778428538549680454,5464,10,199637251958396,73570847941180,0,0,0⟩,⟨71992,1340,1708536,782759266826159875,5374,10,1314668838035999,375648325516694,0,0,0⟩,⟨72157,1340,1730544,787241635144436356,5284,10,1354139908324060,273241365778768,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx115 : GapPairSpan 7 31 2 1730545 1951668 4 :=
  bk0 bx111 (Tilt.agreeTrim (xs:=[⟨72319,1340,1752089,791667434536279713,5134,10,1398693669255963,167276173495650,0,0,0⟩,⟨72551,1348,1772089,795830104537128351,5073,10,1218255883339279,52751245619904,0,0,0⟩,⟨72623,1340,1792519,799975502825098328,4977,11,78361691939285,50597731727993,0,0,0⟩,⟨72788,1340,1814462,804422026910474837,4887,11,118157727563985,66403323136067,0,0,0⟩,⟨72960,1340,1837337,809076010676889426,4797,11,159928593543841,75922522280694,0,0,0⟩,⟨73220,1348,1860534,813833461544935672,4893,0,0,0,0,0,0⟩,⟨72875,1300,1883629,818413495002376184,4773,11,1328046313565400,395940626665892,0,0,0⟩,⟨73046,1300,1907070,823198769883033544,4623,11,1373103438449254,286590505719423,0,0,0⟩,⟨73301,1308,1929868,827916595989391152,4489,11,1200207602738834,146125129123735,0,0,0⟩,⟨73461,1308,1951667,832407265279062970,4459,11,1242511953955024,47952626946117,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx116 : GapPairSpan 7 31 2 1951668 2193803 4 :=
  bk0 bx111 (Tilt.agreeTrim (xs:=[⟨73533,1300,1973829,836906761591074097,4333,12,123967641307997,78642634513391,0,0,0⟩,⟨73705,1300,1997407,841684263917623384,4273,12,169697957868111,92389916400507,0,0,0⟩,⟨73978,1308,2022106,846719960739702103,4339,0,0,0,0,0,0⟩,⟨74159,1308,2046766,851773030453029836,4129,12,43812152889822,15603600380323,0,0,0⟩,⟨73852,1267,2071296,856657429575191475,4099,12,1234324511842433,324100588985970,0,0,0⟩,⟨74027,1267,2095910,861690755716208339,4039,12,1284479893232277,216663863826541,0,0,0⟩,⟨74198,1267,2119961,866630031658263080,3979,12,1333799131907892,102610500691171,0,0,0⟩,⟨74365,1267,2143449,871461696655962327,3859,13,11250867317807,7511751367815,0,0,0⟩,⟨74541,1267,2168204,876474323583940431,3799,13,61592588607002,35306530398548,0,0,0⟩,⟨74723,1267,2193802,881680837646088272,3739,13,114033489644880,54231854072674,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx117 : GapPairSpan 7 31 2 2193803 2318473 4 :=
  bk0 bx111 (Tilt.agreeTrim (xs:=[⟨74906,1267,2219541,886938875234991974,3709,13,167192618725542,63097125866457,0,0,0⟩,⟨69736,850,2246741,890925035858416849,3691,13,12141318162109927,3322253773064831,0,0,0⟩,⟨69902,850,2281531,897333071198708165,3601,13,12217248611307885,1721639179040239,0,0,0⟩,⟨70078,850,2318472,904162763587412684,3541,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx118 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 5 1050000 850 218220447510548150876 :=
  SlopeTrim.PairCard.zero_grade bx169 (by decide) (by decide)
private theorem bx119 : GapPairSpan 7 31 2 917497 1344176 5 :=
  bk0 bx118 (Tilt.agreeTrim (xs:=[⟨68403,1558,1052502,648610910419928752,13577,6,545665806500031,36556178641332,0,0,0⟩,⟨68151,1469,1088415,655498431231513215,13421,7,1316174571877646,1116100412199177,0,0,0⟩,⟨68539,1473,1132377,664490302825548244,12480,7,1262608341802378,858935292887281,0,0,0⟩,⟨68926,1473,1179133,674113258184222052,11630,7,1307447471767543,656242431612998,0,0,0⟩,⟨69287,1473,1222770,683155106693461842,10879,7,1351230648999225,453289883701293,0,0,0⟩,⟨69584,1473,1258814,690725631316659449,9769,7,1414234821632566,279972573484205,0,0,0⟩,⟨69802,1473,1285191,696249406486655249,9529,7,1483029739217332,144368880901668,0,0,0⟩,⟨69952,1473,1303258,700064670116750571,9409,7,1531679495439533,43541242981015,0,0,0⟩,⟨69746,1425,1322915,703974798278166807,9079,8,1276992769585347,579036798666121,0,0,0⟩,⟨69915,1425,1344175,708292136255939837,8809,8,1310394261626395,487908715440009,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx120 : GapPairSpan 7 31 2 1344176 1532958 5 :=
  bk0 bx118 (Tilt.agreeTrim (xs:=[⟨70091,1425,1366086,712855164903524567,8004,8,1348097230339398,389267806436694,0,0,0⟩,⟨70264,1425,1387810,717319242976631200,7534,8,1382528884507771,284639230444980,0,0,0⟩,⟨70424,1425,1407834,721419609852664495,7744,8,1422906142894377,184262828189222,0,0,0⟩,⟨70561,1425,1424954,724994632236213430,7504,8,1476597795116702,94782680886950,0,0,0⟩,⟨70684,1425,1440351,728187220930361793,7264,9,62209509393315,39095709323889,0,0,0⟩,⟨70821,1425,1457485,731680284498552747,6934,9,89313235080671,50291503690692,0,0,0⟩,⟨70968,1425,1475869,735429657101185445,6724,9,118027403974041,58183011372960,0,0,0⟩,⟨71119,1425,1494754,739291764887787206,6544,9,147524083855231,62096032946601,0,0,0⟩,⟨71286,1427,1513394,743161365932371767,5803,9,126670105946186,44311149808796,0,0,0⟩,⟨71017,1379,1532957,747017032942345014,5593,9,1382105152142849,380339369088870,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx121 : GapPairSpan 7 31 2 1532958 1729476 5 :=
  bk0 bx118 (Tilt.agreeTrim (xs:=[⟨71238,1387,1552262,750990746390985450,5497,9,1209883413490318,243846818040265,0,0,0⟩,⟨71385,1387,1571073,754874570782650273,5227,9,1241364273259480,161113497425488,0,0,0⟩,⟨71523,1387,1588881,758529431261296300,5077,9,1270947169337653,78614838984718,0,0,0⟩,⟨71578,1379,1605474,761936145258132167,4987,10,109619494997091,74419185816392,0,0,0⟩,⟨71721,1379,1623955,765673192347970974,4837,10,140760924335461,85637115545810,0,0,0⟩,⟨71952,1387,1644003,769761565970683421,4639,0,0,0,0,0,0⟩,⟨72118,1387,1665333,774096765928785760,4519,10,1353644456968,609874290005,0,0,0⟩,⟨72283,1387,1686534,778439020378348412,4399,10,37338552224165,13802832572307,0,0,0⟩,⟨71976,1339,1707781,782646576833286940,4249,10,1335599490298431,385475623460727,0,0,0⟩,⟨72139,1339,1729475,787074331991916632,4129,10,1374796321323594,283015760346327,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx122 : GapPairSpan 7 31 2 1729476 1947172 5 :=
  bk0 bx118 (Tilt.agreeTrim (xs:=[⟨72376,1347,1750286,791381822122815435,4009,10,1201720866535881,151984610020182,0,0,0⟩,⟨72526,1347,1770131,795470157200817349,3919,10,1237674351068491,62836486581308,0,0,0⟩,⟨72593,1339,1789899,799494638699179729,3829,11,97274463617814,63781819072524,0,0,0⟩,⟨72754,1339,1811327,803831900499610804,3709,11,136272118040640,78213096862947,0,0,0⟩,⟨72922,1339,1833686,808375277030123578,3619,11,177228840097153,86603774867115,0,0,0⟩,⟨73181,1347,1856790,813105700415794722,3511,11,3614797554699,1447799890358,0,0,0⟩,⟨72845,1300,1879516,817623243248450891,3433,11,1317310963650831,413408425741678,0,0,0⟩,⟨73014,1300,1902683,822344632919332563,3343,11,1361998934061847,307065959938008,0,0,0⟩,⟨73268,1308,1925372,827030790433625647,3271,11,1189043036910925,165158977737429,0,0,0⟩,⟨73428,1308,1947171,831517796026893388,3211,11,1231330525347897,68639499538073,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx123 : GapPairSpan 7 31 2 1947172 2186489 5 :=
  bk0 bx118 (Tilt.agreeTrim (xs:=[⟨73496,1300,1968757,835916109399261948,3133,12,111911562000283,73159775892450,0,0,0⟩,⟨73664,1300,1991787,840577326335499726,3043,12,156576433882797,88602847208435,0,0,0⟩,⟨73933,1308,2015975,845511710340043029,3013,0,0,0,0,0,0⟩,⟨74113,1308,2040499,850518565059037714,2893,12,29469823679993,11200138333946,0,0,0⟩,⟨73806,1267,2064773,855368535722837435,2863,12,1219277679995234,350489309600985,0,0,0⟩,⟨73980,1267,2089299,860366595724045228,2803,12,1269123458294982,246079545065596,0,0,0⟩,⟨74152,1267,2113491,865328057640919180,2743,12,1318708093194212,133996686853081,0,0,0⟩,⟨74318,1267,2136839,870136358785689245,2683,12,1366859739989441,17149359454442,0,0,0⟩,⟨74491,1267,2161171,875072921899970763,2593,13,45645840981746,27390046814993,0,0,0⟩,⟨74671,1267,2186488,880214819011380566,2533,13,97461615665372,49069877174295,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx124 : GapPairSpan 7 31 2 2186489 2318473 5 :=
  bk0 bx118 (Tilt.agreeTrim (xs:=[⟨74854,1267,2212227,885465742544083512,2503,13,150538574686550,61012156935014,0,0,0⟩,⟨75048,1268,2237711,890691621562236253,2455,13,174847646746652,53866847224832,0,0,0⟩,⟨69847,850,2269951,895226177891740668,2407,13,12191350577805061,2256532750647275,0,0,0⟩,⟨70042,850,2310812,902778989789234007,2347,13,12280733252863490,358850161426293,0,0,0⟩,⟨70078,850,2318472,904183435792028664,2347,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx125 : SlopeTrim.PairCard 31 7 80000 30900 8900 13750 2 0 6 1050000 850 218220447510548150876 :=
  SlopeTrim.PairCard.zero_grade bx169 (by decide) (by decide)
private theorem bx126 : GapPairSpan 7 31 2 917497 1387842 6 :=
  bk0 bx125 (Tilt.agreeTrim (xs:=[⟨68523,1522,1092546,652259561499505372,13733,2,13490258323778992,4482017702901959,0,0,0⟩,⟨69278,1526,1177684,673983712219018501,13733,2,13299802675859171,99287848803163,0,0,0⟩,⟨69297,1470,1226682,683664243675531619,13301,7,1441937466740868,462200628110128,0,0,0⟩,⟨69591,1470,1262327,691276987683798716,11871,7,1505895675095659,277937890808690,0,0,0⟩,⟨69858,1478,1287439,696614558709701076,11288,7,1263529518183509,112165815039247,0,0,0⟩,⟨69644,1430,1305539,700307306881057630,10897,8,1101625765503873,572539129424204,0,0,0⟩,⟨69743,1422,1325552,704354044406016611,10699,8,1322034852540416,586161761764221,0,0,0⟩,⟨69913,1422,1346858,708737851118938692,10222,8,1349282519168541,488578584926740,0,0,0⟩,⟨70083,1422,1368164,713191863528441178,9307,8,1397509979585056,392457932156040,0,0,0⟩,⟨70240,1422,1387841,717250161452574849,9157,8,1455840315076722,299560648327783,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx127 : GapPairSpan 7 31 2 1387842 1565396 6 :=
  bk0 bx125 (Tilt.agreeTrim (xs:=[⟨70452,1430,1406239,721306661599324656,0,8,1289993434719065,174899851443424,0,0,0⟩,⟨70587,1430,1423064,724776850617431287,0,8,1315186480033966,93903905284102,0,0,0⟩,⟨70706,1430,1437895,727844833529451974,0,8,1337471909208067,19826567990045,0,0,0⟩,⟨70833,1430,1453723,731066428686486655,0,0,0,0,0,0,0⟩,⟨70974,1430,1471295,734629099571973741,0,0,0,0,0,0,0⟩,⟨71122,1430,1489740,738385372624626846,0,9,13856038420071,6097325012152,0,0,0⟩,⟨71269,1430,1508061,742136323361600836,0,9,42001422800632,15547210927808,0,0,0⟩,⟨70997,1382,1526904,745868757377885919,0,9,1295695835701243,386478610172850,0,0,0⟩,⟨71146,1382,1546181,749787871373590764,0,9,1327517145863156,298350039095031,0,0,0⟩,⟨71295,1382,1565395,753720665033614472,0,9,1359488593939069,205890871688747,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx128 : GapPairSpan 7 31 2 1565396 1764437 6 :=
  bk0 bx125 (Tilt.agreeTrim (xs:=[⟨71439,1382,1583964,757534779735311602,0,9,1390528071789859,112093502857449,0,0,0⟩,⟨71568,1382,1600520,760984715712405969,0,9,1441302882031141,25159461929986,0,0,0⟩,⟨71708,1382,1618653,764639549282814618,0,10,53063138787460,33356153302647,0,0,0⟩,⟨71861,1382,1638383,768637837462917162,0,10,86266051316190,47735193656053,0,0,0⟩,⟨72021,1382,1659016,772834874826754418,0,10,121195954172751,57524434669457,0,0,0⟩,⟨72184,1382,1680035,777127246813283498,0,10,157000913947958,61930387522844,0,0,0⟩,⟨71944,1341,1700912,781282439910667082,0,10,1270245179245229,399897743807793,0,0,0⟩,⟨72105,1341,1722308,785643540446178326,0,10,1308753175136891,305201336297868,0,0,0⟩,⟨72266,1341,1743704,790021664479254362,0,10,1347470549365337,204250678060840,0,0,0⟩,⟨72422,1341,1764436,794280068683036151,0,10,1385183851431550,100418220186634,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx129 : GapPairSpan 7 31 2 1764437 1985016 6 :=
  bk0 bx125 (Tilt.agreeTrim (xs:=[⟨72568,1341,1783838,798288114454137910,0,11,32040479109124,21749401457031,0,0,0⟩,⟨72727,1341,1804969,802560402386265148,0,11,70358494021575,42088574371312,0,0,0⟩,⟨72895,1341,1827295,807092576926042268,0,11,111109807777272,57003200295095,0,0,0⟩,⟨73067,1341,1850153,811751899838203462,0,11,153108249406832,65199382742058,0,0,0⟩,⟨73249,1342,1872909,816412621389566658,0,11,168149358042389,57007881912297,0,0,0⟩,⟨72976,1301,1895980,820993663989972558,0,11,1321596294017733,331750192762538,0,0,0⟩,⟨73145,1301,1919129,825725370521258674,0,11,1366412843092290,222337111748129,0,0,0⟩,⟨73305,1301,1941046,830251235842397446,0,11,1439626584383701,113887695720478,0,0,0⟩,⟨73460,1301,1962277,834617229345788647,0,12,71357657732759,48412440435138,0,0,0⟩,⟨73626,1301,1985015,839214148851034000,0,12,115349208858950,68253180823281,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx130 : GapPairSpan 7 31 2 1985016 2229504 6 :=
  bk0 bx125 (Tilt.agreeTrim (xs:=[⟨73800,1301,2008849,844052846808610234,0,12,161778036082754,81016764827376,0,0,0⟩,⟨74071,1309,2033187,849038713699549332,0,0,0,0,0,0,0⟩,⟨74166,1302,2057314,853969883885936067,0,12,229441468768823,72482932260976,0,0,0⟩,⟨73962,1270,2081701,858839407365201915,0,12,1169809689971452,260728724502418,0,0,0⟩,⟨74134,1270,2105828,863785821985240539,0,12,1219106709702721,159512939997876,0,0,0⟩,⟨74300,1270,2129158,868579754880227253,0,12,1266977847639906,53019512133063,0,0,0⟩,⟨74469,1270,2152871,873416222811458276,0,0,0,0,0,0,0⟩,⟨74649,1270,2178129,878523479641508171,0,0,0,0,0,0,0⟩,⟨74833,1270,2203947,883784145162671946,0,13,47438597511631,20724889297559,0,0,0⟩,⟨74913,1262,2229503,888993751363440993,0,13,329278958821701,111753920316344,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx131 : GapPairSpan 7 31 2 2229504 2318473 6 :=
  bk0 bx125 (Tilt.agreeTrim (xs:=[⟨69797,850,2259426,893298918146113343,0,13,12168399751915044,2740842177397063,0,0,0⟩,⟨69978,850,2297546,900306522504915774,0,13,12251302962252878,977976859238066,0,0,0⟩,⟨70078,850,2318472,904187698352533565,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private def pc7113bx170 : List Node := [⟨1,3076551⟩,⟨561,3114897⟩,⟨1123,3254433⟩,⟨1685,3482826⟩,⟨2247,3784046⟩,⟨2809,4142207⟩,⟨3370,4543004⟩,⟨3932,4977248⟩,⟨4494,5436284⟩,⟨5056,5914238⟩,⟨5618,6406802⟩,⟨6180,6910800⟩,⟨6741,7422945⟩,⟨7303,7943282⟩,⟨7865,8469542⟩,⟨8427,9000674⟩,⟨8989,9535853⟩,⟨9550,10073466⟩,⟨10112,10614909⟩,⟨10674,11158802⟩,⟨11236,11704802⟩,⟨11798,12252624⟩,⟨12360,12802033⟩,⟨12921,13351849⟩,⟨13483,13903868⟩,⟨14045,14456969⟩,⟨14607,15011032⟩,⟨15169,15565953⟩,⟨15730,16120654⟩,⟨16292,16677035⟩,⟨16854,17234042⟩,⟨17416,17791614⟩,⟨17978,18349700⟩,⟨18540,18908254⟩,⟨19101,19466241⟩,⟨19663,20025614⟩,⟨20225,20590760⟩,⟨20787,21156645⟩,⟨21349,21722533⟩,⟨21910,22287417⟩,⟨22472,22853309⟩,⟨23034,23419204⟩,⟨23596,23985101⟩,⟨24158,24551000⟩,⟨24720,25116900⟩,⟨25281,25681795⟩,⟨25843,26247698⟩,⟨26405,26813603⟩,⟨26967,27379509⟩,⟨27529,27945416⟩,⟨28090,28510318⟩,⟨28652,29076227⟩,⟨29214,29642137⟩,⟨29776,30208048⟩,⟨30338,30773961⟩,⟨30900,31339873⟩]
theorem bx170 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 0 1050000 850 221951261121425353654:=by
  have hp : Affine.ClipLin.linearPage 31 7 6 80000 30900 1050000 850 49666 0 3037896 pc7113bx170=true:=by decide +kernel
  exact SlopeTrim.pairCard hp (by decide) (by decide) (by decide) (by decide) (PairCalc.enough (by decide +kernel))
private theorem bx133 : GapPairSpan 7 31 3 917497 1474944 0 :=
  bk0 bx170 (Tilt.agreeTrim (xs:=[⟨68391,1538,1065403,655247679731955660,8850,6,159108884100221,2829004321255,0,0,0⟩,⟨68601,1490,1126343,667245142297572961,8101,0,0,0,0,0,0⟩,⟨68795,1442,1189359,679516535889368363,7891,7,1211775368431904,560951815546340,0,0,0⟩,⟨69268,1442,1247818,691336771945262469,7711,7,1277761110062954,306552702843014,0,0,0⟩,⟨69648,1442,1294783,700901458868249938,7711,7,1334661836090861,81089626554180,0,0,0⟩,⟨69974,1442,1335074,709132937385272009,7332,8,37233701271746,15156160589615,0,0,0⟩,⟨69896,1394,1372667,716469267829352773,7332,8,1281680718802378,337913822934370,0,0,0⟩,⟨70179,1394,1408847,723768883405494908,7272,8,1331024156572574,167220876970524,0,0,0⟩,⟨70427,1394,1440553,730244968270386486,7092,9,34476416492932,21640216823564,0,0,0⟩,⟨70696,1394,1474943,737129558810354215,6912,9,80168649198516,39803276821649,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx134 : GapPairSpan 7 31 3 1474944 1790869 0 :=
  bk0 bx170 (Tilt.agreeTrim (xs:=[⟨70967,1394,1509589,744087959459233097,6882,9,129490496168412,47177310247636,0,0,0⟩,⟨71222,1394,1542190,750676629951266527,6852,9,176343769258609,42316746326378,0,0,0⟩,⟨71094,1353,1573359,756813229384585777,6818,9,1277233634798165,154630904646260,0,0,0⟩,⟨71316,1353,1602701,762729451115293349,6818,9,1323006781226673,12087254490043,0,0,0⟩,⟨71557,1353,1634445,769087587011284159,6548,10,34501882698076,19609863329314,0,0,0⟩,⟨71807,1353,1667374,775682391145197951,6488,10,85699272297052,37943922952383,0,0,0⟩,⟨72054,1353,1699908,782233035501180304,6458,10,137241019282494,43731753626652,0,0,0⟩,⟨71881,1312,1730967,788337767066304426,6428,10,1272001708887421,254614813501165,0,0,0⟩,⟨72105,1312,1761393,794472374200559471,6398,10,1323369840222248,111298884839553,0,0,0⟩,⟨72322,1312,1790868,800447298371625083,6188,11,43645933095058,28456834033488,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx135 : GapPairSpan 7 31 3 1790869 2102293 0 :=
  bk0 bx170 (Tilt.agreeTrim (xs:=[⟨72553,1312,1822244,806703096465084625,6128,11,96440178199525,51335382331702,0,0,0⟩,⟨72790,1312,1854436,813154049108911792,6098,11,151567617896462,62066958030507,0,0,0⟩,⟨73109,1320,1885986,819527026643143361,6224,0,0,0,0,0,0⟩,⟨72820,1273,1916851,825620627907846756,5620,11,1317300315415071,225792904176885,0,0,0⟩,⟨73132,1282,1946443,831621991701891356,5835,11,1128456862299409,66038729570523,0,0,0⟩,⟨73257,1274,1976437,837599807614366262,5865,12,82813350323027,51711273680597,0,0,0⟩,⟨73482,1274,2007910,843884753533072614,5775,12,139316571790942,70267328220576,0,0,0⟩,⟨73804,1282,2039855,850303156325228231,5931,0,0,0,0,0,0⟩,⟨74030,1282,2071270,856659629951672145,5721,12,32378967024308,8505061765135,0,0,0⟩,⟨73759,1241,2102292,862735072046011458,5703,12,1238727959262790,178789181009929,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx136 : GapPairSpan 7 31 3 2102293 2318473 0 :=
  bk0 bx170 (Tilt.agreeTrim (xs:=[⟨73969,1241,2132446,868827216403449643,5703,12,1297175445190965,38013083534076,0,0,0⟩,⟨74185,1241,2163463,875047242134872710,5493,13,43104002237707,25487931376894,0,0,0⟩,⟨74408,1241,2195484,881447810036985467,5463,13,104662024138286,49103443240049,0,0,0⟩,⟨74632,1241,2227649,887912643267831511,5433,13,167077193206263,57885940241136,0,0,0⟩,⟨69814,851,2260462,892741726984112275,5481,13,11421164741891382,2527396265705562,0,0,0⟩,⟨69999,850,2301947,900305016732090207,5421,13,11536334179849815,727225961006233,0,0,0⟩,⟨70078,850,2318472,903323478327932465,5511,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx137 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 1 1050000 850 221951261121425353654 :=
  SlopeTrim.PairCard.zero_grade bx170 (by decide) (by decide)
private theorem bx138 : GapPairSpan 7 31 3 917497 1462671 1 :=
  bk0 bx137 (Tilt.agreeTrim (xs:=[⟨68347,1538,1060304,654238416663203795,9110,6,138815630267453,5168306546822,0,0,0⟩,⟨68526,1490,1117372,665481048668724131,8360,0,0,0,0,0,0⟩,⟨68711,1442,1178871,677491100872981721,7951,7,1185714435461927,596326467349491,0,0,0⟩,⟨69185,1442,1237542,689307105870548224,7801,7,1253198513415476,349784961050352,0,0,0⟩,⟨69574,1442,1285637,699081695960820084,7801,7,1311353947308918,125425634463792,0,0,0⟩,⟨69892,1442,1324940,707110259794142624,7561,8,16409078519457,7313740323226,0,0,0⟩,⟨69808,1394,1361417,714257145017999497,7381,8,1255363863693787,384849783103513,0,0,0⟩,⟨70089,1394,1397341,721489733141697244,7321,8,1304495667987441,221144819203803,0,0,0⟩,⟨70345,1394,1429945,728209162637398209,6607,8,1342971020205013,60636157970987,0,0,0⟩,⟨70600,1394,1462670,734724230589199241,6877,9,52551956391499,28552112354338,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx139 : GapPairSpan 7 31 3 1462671 1773618 1 :=
  bk0 bx137 (Tilt.agreeTrim (xs:=[⟨70865,1394,1496549,741512856353352616,6847,9,100720171764237,41705598772020,0,0,0⟩,⟨71120,1394,1529149,748085821921171541,6817,9,147522738524965,42739522639295,0,0,0⟩,⟨70991,1353,1559893,754129009042043056,6769,9,1246542449589619,214948495288084,0,0,0⟩,⟨71215,1353,1589398,760088075934944251,6739,9,1292193466984238,77380573443292,0,0,0⟩,⟨71442,1353,1619297,766103315924799830,6589,10,3283644697315,2056073347287,0,0,0⟩,⟨71684,1353,1651173,772482944876643879,6409,10,51341522992993,25904805075508,0,0,0⟩,⟨71929,1353,1683424,778964891367732622,6349,10,101976467810589,38907159441161,0,0,0⟩,⟨72164,1353,1714397,785214837934185135,6319,10,151341168688763,39859956015694,0,0,0⟩,⟨71982,1312,1744686,791151722207818699,6289,10,1286496039557329,190188856189745,0,0,0⟩,⟨72195,1312,1773617,797016476143837377,6169,10,1342307315112311,50298632645981,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx140 : GapPairSpan 7 31 3 1773618 2079832 1 :=
  bk0 bx137 (Tilt.agreeTrim (xs:=[⟨72415,1312,1803500,803009556344463981,6019,11,56919199095521,34368127859632,0,0,0⟩,⟨72645,1312,1834741,809251794397993723,5959,11,109897370777123,53259627058555,0,0,0⟩,⟨72877,1312,1866253,815580448688277693,5929,11,164144945439857,59818003779659,0,0,0⟩,⟨73102,1312,1896815,821755401376156173,5869,11,216935064315608,53764549993594,0,0,0⟩,⟨72969,1280,1926862,827678838793795216,5839,11,1142054045741216,152140851537226,0,0,0⟩,⟨73176,1280,1955681,833510338769999064,5839,11,1194683365430658,27813539807217,0,0,0⟩,⟨73392,1280,1985754,839512213944811563,5839,0,0,0,0,0,0⟩,⟨73619,1280,2017357,845811010845261287,5839,0,0,0,0,0,0⟩,⟨73847,1280,2049100,852219792822156554,5514,12,40321398799826,14001374397089,0,0,0⟩,⟨73698,1249,2079831,858298814485263028,5514,12,965203397325131,222011067384771,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx141 : GapPairSpan 7 31 3 2079832 2318473 1 :=
  bk0 bx137 (Tilt.agreeTrim (xs:=[⟨73815,1241,2110333,864406030721682014,5484,12,1247624796884152,141803668301251,0,0,0⟩,⟨74020,1241,2139770,870364313923757638,5454,12,1304542195193047,1781563209072,0,0,0⟩,⟨74236,1241,2170786,876554051610008756,5244,13,50944050373476,28700725644901,0,0,0⟩,⟨74457,1241,2202520,882904979539204999,5214,13,112160498183922,49611030904472,0,0,0⟩,⟨74677,1241,2234111,889261660488062379,5184,13,173660642412366,55886022394369,0,0,0⟩,⟨69840,850,2268467,894262682409089202,5226,13,11462828274176328,2186579619789837,0,0,0⟩,⟨70046,850,2311797,902156935217031040,5136,13,11552943717399217,294173810247954,0,0,0⟩,⟨70078,850,2318472,903372994493941618,5256,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx142 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 2 1050000 850 221951261121425353654 :=
  SlopeTrim.PairCard.zero_grade bx170 (by decide) (by decide)
private theorem bx143 : GapPairSpan 7 31 3 917497 1448686 2 :=
  bk0 bx142 (Tilt.agreeTrim (xs:=[⟨68308,1538,1055785,653325776720805187,9554,6,118193732072406,6438019944236,0,0,0⟩,⟨68418,1483,1109886,663967542640305612,8631,7,116272600039756,89074434777770,0,0,0⟩,⟨68593,1435,1170213,675714242263350262,8276,7,1333146121174358,714504358622107,0,0,0⟩,⟨69118,1443,1228395,687494067971348952,8053,7,1206739251665516,378924337390315,0,0,0⟩,⟨69509,1443,1276686,697315451218839731,7933,7,1263441718122549,163983692235571,0,0,0⟩,⟨69747,1435,1313620,704840855136026637,7777,8,165384475911769,80855712193787,0,0,0⟩,⟨70098,1443,1349432,712122782244774577,7464,8,8276613519387,2915714194877,0,0,0⟩,⟨69998,1395,1384681,718989997137737652,7374,8,1251004665291251,272492852737924,0,0,0⟩,⟨70257,1395,1417769,725684026528096743,7284,8,1296297543505447,118738924463854,0,0,0⟩,⟨70499,1395,1448685,731948356992664209,7134,9,259716186871,154962419527,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx144 : GapPairSpan 7 31 3 1448686 1753463 2 :=
  bk0 bx142 (Tilt.agreeTrim (xs:=[⟨70756,1395,1481518,738535469328173876,6894,9,44687682538004,21066339235997,0,0,0⟩,⟨71011,1395,1514095,745097128697722641,6774,9,90416986355576,31387467099547,0,0,0⟩,⟨71248,1395,1544373,751225314170476261,6714,9,133834169693595,31001328606812,0,0,0⟩,⟨71106,1354,1573843,757003515439049668,6636,9,1232589375088007,146950209578039,0,0,0⟩,⟨71316,1354,1601483,762603976963745734,6576,9,1275269246082093,17576399940851,0,0,0⟩,⟨71545,1354,1631624,768605192026553146,6546,0,0,0,0,0,0⟩,⟨71785,1354,1663213,774941922029516793,6306,10,35816144403121,16426344273201,0,0,0⟩,⟨72023,1354,1694538,781257300744177597,6156,10,84550474987623,28673959073446,0,0,0⟩,⟨71872,1316,1724339,787129707549307157,6126,10,1138073828622549,256581502324757,0,0,0⟩,⟨72087,1316,1753462,793001168313287612,6066,10,1186911983230244,135731687291245,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx145 : GapPairSpan 7 31 3 1753463 2052983 2 :=
  bk0 bx142 (Tilt.agreeTrim (xs:=[⟨72291,1316,1781087,798600517316215447,6006,10,1233563834087994,11072447592197,0,0,0⟩,⟨72510,1316,1810743,804502051802861374,6006,0,0,0,0,0,0⟩,⟨72741,1316,1842025,810757991541343556,5826,11,7197603129312,3288184178021,0,0,0⟩,⟨72970,1316,1873035,817012807836704447,5646,11,59539009636056,20156965508233,0,0,0⟩,⟨72743,1275,1903010,822901411442898774,5616,11,1228148011382111,275356945880783,0,0,0⟩,⟨72955,1275,1932641,828868320940761937,5586,11,1281963332619683,142518071756498,0,0,0⟩,⟨73157,1275,1960874,834603622817288200,5406,12,13074886411937,8940603976766,0,0,0⟩,⟨73372,1275,1990925,840586803597847003,5316,12,67216898545852,38257457404086,0,0,0⟩,⟨73594,1275,2021953,846793153562765907,5286,12,124002904541185,55900738693826,0,0,0⟩,⟨73816,1275,2052982,853035558336192688,5226,12,181129976098169,60214053714946,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx146 : GapPairSpan 7 31 3 2052983 2318473 2 :=
  bk0 bx142 (Tilt.agreeTrim (xs:=[⟨73651,1243,2083352,859030366754854709,5196,12,1133716672757658,245544043779330,0,0,0⟩,⟨73860,1243,2113226,865070057356276926,5166,12,1191272429224232,122251933635674,0,0,0⟩,⟨74061,1243,2142131,870899135317846805,5136,0,0,0,0,0,0⟩,⟨74277,1243,2173098,877049907009495771,5106,0,0,0,0,0,0⟩,⟨74498,1243,2204781,883397722002687644,5016,13,54442172213055,23611392978952,0,0,0⟩,⟨74717,1243,2236178,889729101740702469,4866,13,114986782157693,36097420695820,0,0,0⟩,⟨69851,850,2270930,894736890958337203,4866,13,11464142133848398,2079117757138902,0,0,0⟩,⟨70060,850,2314731,902740415118819180,4776,13,11555742635342180,164909489436397,0,0,0⟩,⟨70078,850,2318472,903421977047214434,4896,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx147 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 3 1050000 850 221951261121425353654 :=
  SlopeTrim.PairCard.zero_grade bx170 (by decide) (by decide)
private theorem bx148 : GapPairSpan 7 31 3 917497 1446099 3 :=
  bk0 bx147 (Tilt.agreeTrim (xs:=[⟨68325,1530,1063529,654909992048123452,9866,6,287853611380867,7175916100974,0,0,0⟩,⟨68480,1482,1118122,665590913370874204,9275,7,134103649707121,98521246680431,0,0,0⟩,⟨68647,1434,1177787,677269408056693119,8456,7,1362309953585449,690774253694300,0,0,0⟩,⟨69158,1442,1234223,688688675264916408,8376,7,1224489731217882,357275184904717,0,0,0⟩,⟨69532,1442,1280379,698108633903486455,8153,7,1278866066283902,147969385743930,0,0,0⟩,⟨69821,1442,1316165,705412916594486967,8003,0,0,0,0,0,0⟩,⟨69964,1425,1350303,712255729921327783,7594,8,446013343013503,155641207093007,0,0,0⟩,⟨69982,1393,1384651,719027063679947145,7419,8,1289587939329717,281044612784983,0,0,0⟩,⟨70235,1393,1416969,725577576484878549,7269,8,1334076643010961,126270712533523,0,0,0⟩,⟨70462,1393,1446098,731491000985773660,7029,9,36403620924561,22079860381177,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx149 : GapPairSpan 7 31 3 1446099 1743742 3 :=
  bk0 bx147 (Tilt.agreeTrim (xs:=[⟨70707,1393,1477442,737761705538838542,6879,9,80361802740903,39133093136166,0,0,0⟩,⟨70953,1393,1508915,744097240910724593,6699,9,124754999769820,45772783786243,0,0,0⟩,⟨71186,1393,1538724,750126949350319497,6579,9,167467392242789,42400916129830,0,0,0⟩,⟨71041,1352,1567672,755803532103798702,6471,9,1265395095527332,180649360866603,0,0,0⟩,⟨71250,1352,1595221,761378704816022811,6381,9,1308067132884244,49275066136291,0,0,0⟩,⟨71468,1352,1623956,767146497120264074,6128,10,18490656244308,11249404222363,0,0,0⟩,⟨71699,1352,1654405,773231547766779721,6038,10,66179068360267,32575287192791,0,0,0⟩,⟨71932,1352,1685118,779405690320323103,5918,10,114595663951557,42981242641620,0,0,0⟩,⟨72156,1352,1714644,785371749639275588,5828,10,161677230600153,42429911637756,0,0,0⟩,⟨71965,1311,1743741,791067924309954109,5780,10,1295568768231298,196200502510125,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx150 : GapPairSpan 7 31 3 1743742 2038295 3 :=
  bk0 bx147 (Tilt.agreeTrim (xs:=[⟨72168,1311,1771335,796671176682142891,5540,10,1357087385086360,62666102586633,0,0,0⟩,⟨72377,1311,1799745,802363090751582994,5480,11,63411451364112,39196503324849,0,0,0⟩,⟨72597,1311,1829650,808333183168070073,5390,11,114344920909230,57635695569687,0,0,0⟩,⟨72821,1311,1860099,814442552777002830,5330,11,166791599827214,64698043168755,0,0,0⟩,⟨73128,1319,1890018,820509216795440433,5240,11,874989600964,239542021571,0,0,0⟩,⟨72893,1278,1919352,826257913700257473,5180,11,1169801907399520,189350259913545,0,0,0⟩,⟨73097,1278,1947798,832007987401040212,5120,11,1221517519740630,65170837520952,0,0,0⟩,⟨73304,1278,1976662,837797458189972746,5090,0,0,0,0,0,0⟩,⟨73524,1278,2007339,843914857419995125,4880,12,8092766078402,4099389323367,0,0,0⟩,⟨73746,1278,2038294,850130584130229820,4820,12,64854874310448,25193905908699,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx151 : GapPairSpan 7 31 3 2038295 2318473 3 :=
  bk0 bx147 (Tilt.agreeTrim (xs:=[⟨73963,1278,2068553,856238931309497851,4760,12,120835434727059,32992539369923,0,0,0⟩,⟨73780,1245,2098397,862117637617690040,4724,12,1101465428600274,175343527988121,0,0,0⟩,⟨73982,1245,2127310,867964967856646400,4664,12,1157121966104005,56579549261173,0,0,0⟩,⟨74088,1237,2156632,873820577665840625,4508,13,128546370185873,79360750392462,0,0,0⟩,⟨74402,1245,2187426,879981970912172803,4604,0,0,0,0,0,0⟩,⟨74622,1245,2218915,886290381147334789,4514,13,19730052243509,7493075604274,0,0,0⟩,⟨74527,1221,2249558,892387974561983782,4364,13,769500238272722,202290876084619,0,0,0⟩,⟨69931,850,2287696,897838337597538692,4316,13,11496483596482647,1349700085317039,0,0,0⟩,⟨70078,850,2318472,903471608166192601,4286,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx152 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 4 1050000 850 221951261121425353654 :=
  SlopeTrim.PairCard.zero_grade bx170 (by decide) (by decide)
private theorem bx153 : GapPairSpan 7 31 3 917497 1443156 4 :=
  bk0 bx152 (Tilt.agreeTrim (xs:=[⟨68342,1529,1066147,655354262494929373,11165,6,285153466077224,4260811335084,0,0,0⟩,⟨68519,1481,1123602,666566166860460352,10638,7,150259941696129,107249592479245,0,0,0⟩,⟨68740,1441,1183307,678329693685396958,9861,7,1169382189123893,568324276126675,0,0,0⟩,⟨69185,1441,1238451,689510719169804696,9162,7,1236062185597160,340715856434117,0,0,0⟩,⟨69544,1441,1282851,698565840969903192,8922,7,1290046140675116,137097913486740,0,0,0⟩,⟨69825,1441,1317605,705734895356199879,8197,0,0,0,0,0,0⟩,⟨69716,1393,1350657,712211511356851573,7837,8,1230742152939160,427818862703048,0,0,0⟩,⟨69976,1393,1383921,718906661860786410,7627,8,1276865260104664,281827636526702,0,0,0⟩,⟨70221,1393,1415265,725253609600372769,7417,8,1320575201942782,133576858729228,0,0,0⟩,⟨70439,1393,1443155,730955526694162584,6963,9,22051320447454,13622333086323,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx154 : GapPairSpan 7 31 3 1443156 1733411 4 :=
  bk0 bx152 (Tilt.agreeTrim (xs:=[⟨70675,1393,1473348,736997549825152733,6723,9,64803061239344,32568640564579,0,0,0⟩,⟨70914,1393,1503925,743140851463866550,6603,9,108646220475966,41930567824455,0,0,0⟩,⟨71142,1393,1533095,749044758395266664,6333,9,150573940626540,41356942363935,0,0,0⟩,⟨70994,1352,1561476,754613890442875730,6176,9,1247668438012831,207608403267363,0,0,0⟩,⟨71200,1352,1588630,760105293718905392,6026,9,1289863157014546,81019923184972,0,0,0⟩,⟨71407,1352,1615916,765594975500919987,5876,0,0,0,0,0,0⟩,⟨71630,1352,1645310,771467330680237729,5636,10,44910508924981,23664430991392,0,0,0⟩,⟨71858,1352,1675364,777498359862748251,5486,10,92447117329736,38113840684999,0,0,0⟩,⟨72081,1352,1704758,783427350415311773,5366,10,139394800003682,41839071860846,0,0,0⟩,⟨71889,1311,1733410,789046469370461290,5246,10,1271919258187824,242744905422732,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx155 : GapPairSpan 7 31 3 1733411 2022036 4 :=
  bk0 bx152 (Tilt.agreeTrim (xs:=[⟨72096,1311,1761542,794722570988339007,5156,10,1319760216583708,110245167628288,0,0,0⟩,⟨72295,1311,1788599,800196519307875289,4976,11,39154219921498,25867170627993,0,0,0⟩,⟨72508,1311,1817552,805964584991884141,4856,11,88467239870900,48674800647963,0,0,0⟩,⟨72728,1311,1847458,811952084677606068,4766,11,139886827686642,61007314537441,0,0,0⟩,⟨72947,1311,1877227,817945202114038800,4646,11,191471961461071,61761072712950,0,0,0⟩,⟨72811,1279,1906374,823700486226374033,4586,11,1114497003660821,235573879138359,0,0,0⟩,⟨73016,1279,1934953,829462954054456686,4496,11,1166305886365919,119373906086288,0,0,0⟩,⟨73211,1279,1962123,834968294585683045,4436,0,0,0,0,0,0⟩,⟨73421,1279,1991382,840785827565902147,4376,0,0,0,0,0,0⟩,⟨73641,1279,2022035,846904315177870357,4226,12,3169563335097,1427853557325,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx156 : GapPairSpan 7 31 3 2022036 2318473 4 :=
  bk0 bx152 (Tilt.agreeTrim (xs:=[⟨73860,1279,2052549,853049327140837278,4106,12,59353023649698,19829095681064,0,0,0⟩,⟨73584,1238,2082307,858887105247025238,4046,12,1263008893228685,278581379758361,0,0,0⟩,⟨73788,1238,2111671,864811667360924067,3836,12,1330298983237389,144410393394418,0,0,0⟩,⟨73983,1238,2139739,870500626307815067,3836,13,64326123733042,43858341496192,0,0,0⟩,⟨74190,1238,2169535,876426534318366925,3776,13,121546932576940,69056837071272,0,0,0⟩,⟨74404,1238,2200339,882584791416390849,3716,13,181217167933124,81664000318312,0,0,0⟩,⟨74722,1246,2231372,888852078160484010,3656,13,11977206342529,3979548158394,0,0,0⟩,⟨69821,850,2264559,893667485757967184,3656,13,11446538009651856,2354115309579317,0,0,0⟩,⟨70021,850,2306532,901318475856797232,3566,13,11534335048048538,525359956641004,0,0,0⟩,⟨70078,850,2318472,903505501579520461,3566,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx157 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 5 1050000 850 221951261121425353654 :=
  SlopeTrim.PairCard.zero_grade bx170 (by decide) (by decide)
private theorem bx158 : GapPairSpan 7 31 3 917497 1456901 5 :=
  bk0 bx157 (Tilt.agreeTrim (xs:=[⟨68511,1520,1092546,660570756906945194,12480,0,0,0,0,0,0⟩,⟨68864,1488,1159389,673607118551756902,12480,0,0,0,0,0,0⟩,⟨69024,1440,1219377,685451570235029237,11218,7,1203893602124917,419445855571270,0,0,0⟩,⟨69419,1440,1268304,695472271731083420,10445,7,1259656603538686,203769675940176,0,0,0⟩,⟨69711,1440,1304443,703018875475261340,9240,7,1316919386489764,31483206921124,0,0,0⟩,⟨69974,1440,1336993,709622120694505127,8910,8,21855182031269,8736270197649,0,0,0⟩,⟨69855,1392,1369457,716010250425581090,8100,8,1266503967479535,349421054626426,0,0,0⟩,⟨70101,1392,1400952,722408671016014293,7397,8,1313740244771612,204615403952713,0,0,0⟩,⟨70320,1392,1428990,728081380533610374,7607,8,1367784771559411,66739406635347,0,0,0⟩,⟨70538,1392,1456900,733716568143216351,7247,9,56469982284681,31923772791521,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx159 : GapPairSpan 7 31 3 1456901 1739258 5 :=
  bk0 bx157 (Tilt.agreeTrim (xs:=[⟨70768,1392,1486347,739669408392656607,6209,9,101271632153306,45875187097827,0,0,0⟩,⟨70996,1392,1515537,745552899475127444,5909,9,143961012103558,49182908183984,0,0,0⟩,⟨70847,1351,1543275,751013867680819263,5518,9,1239291421706829,292260112691260,0,0,0⟩,⟨71055,1351,1570713,756544235288561118,5248,9,1282254215701328,168181406778178,0,0,0⟩,⟨71253,1351,1596831,761831713280796560,5038,9,1323327724830717,41722502310660,0,0,0⟩,⟨71459,1351,1624005,767272703741782974,4828,10,33087633333479,20123774797528,0,0,0⟩,⟨71679,1351,1653026,773070600261465556,4618,10,79062292618356,39332694357033,0,0,0⟩,⟨71902,1351,1682442,778978284983206324,4408,10,126032000282084,48557205064735,0,0,0⟩,⟨72118,1351,1710935,784729633826951390,4228,10,171890154800486,47542174048649,0,0,0⟩,⟨71922,1310,1739257,790273021202246378,4071,10,1304831866029116,219922585818345,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx160 : GapPairSpan 7 31 3 1739258 2025833 5 :=
  bk0 bx157 (Tilt.agreeTrim (xs:=[⟨72201,1318,1766146,795749873905621800,3933,10,1138374852081182,75100153701370,0,0,0⟩,⟨72317,1310,1792992,801117792359450804,3795,11,70572583462599,45441007643962,0,0,0⟩,⟨72528,1310,1821696,806836441222086912,3675,11,119739600270216,63988041391960,0,0,0⟩,⟨72746,1310,1851352,812775500501491082,3555,11,170963878639985,72021038230784,0,0,0⟩,⟨73050,1318,1880940,818758188345462348,3433,11,4772281879601,1471749711130,0,0,0⟩,⟨72814,1277,1909866,824431202217825423,3325,11,1172804590499168,232275652807372,0,0,0⟩,⟨73017,1277,1938195,830144978055939528,3235,11,1224421736980254,110179459967144,0,0,0⟩,⟨73214,1277,1965686,835697786036201143,3145,0,0,0,0,0,0⟩,⟨73427,1277,1995410,841604170964946625,3025,12,8134448540073,4490665908135,0,0,0⟩,⟨73645,1277,2025832,847696597492349106,2935,12,63942928000796,27879413218608,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx161 : GapPairSpan 7 31 3 2025833 2318473 5 :=
  bk0 bx157 (Tilt.agreeTrim (xs:=[⟨73861,1277,2055975,853764865506726181,2875,12,119734575522007,38436980186094,0,0,0⟩,⟨73595,1237,2085611,859575605157665300,2785,12,1295600740912558,269440710419959,0,0,0⟩,⟨73809,1238,2114693,865450798031796303,2628,12,1338774967709229,129897084440934,0,0,0⟩,⟨74005,1238,2142906,871153806541473421,2628,13,68826523760608,46095266229838,0,0,0⟩,⟨74212,1238,2172702,877082069208225036,2568,13,126152880557878,70149633022010,0,0,0⟩,⟨74425,1238,2203362,883213949473366107,2508,13,185652146750117,81521677446006,0,0,0⟩,⟨74742,1246,2234260,889451998255723129,2460,13,16159823929876,5191234942561,0,0,0⟩,⟨69838,850,2268206,894342108812958873,2412,13,11453263595680624,2196158401109627,0,0,0⟩,⟨70043,850,2310992,902176814193540330,2352,13,11543318197605346,329376297447540,0,0,0⟩,⟨70078,850,2318472,903526903530017933,2322,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx162 : SlopeTrim.PairCard 31 7 80000 30900 8900 12483 3 0 6 1050000 850 221951261121425353654 :=
  SlopeTrim.PairCard.zero_grade bx170 (by decide) (by decide)
private theorem bx163 : GapPairSpan 7 31 3 917497 1470218 6 :=
  bk0 bx162 (Tilt.agreeTrim (xs:=[⟨68293,1486,1092546,655801512541058983,12480,2,13877663212276099,4610729513066050,0,0,0⟩,⟨69038,1486,1181911,678295142102343353,12480,7,19435647590407,9549301048266,0,0,0⟩,⟨69221,1438,1245593,690647034552760971,12480,7,1241110751820333,308293948464525,0,0,0⟩,⟨69589,1438,1291201,699995992292047433,11968,7,1285054562243890,95634954280151,0,0,0⟩,⟨69867,1438,1325656,707150264130371642,10976,8,25400662677443,11252029241249,0,0,0⟩,⟨69749,1390,1357903,713505488697042699,10348,8,1254842156158556,401510812279767,0,0,0⟩,⟨69995,1390,1389370,719883849269276915,9975,8,1300298873043619,259971482220035,0,0,0⟩,⟨70213,1390,1417394,725639179329839332,9210,8,1374068450346353,127828244394670,0,0,0⟩,⟨70409,1390,1442523,731009318558143432,150,9,90281568273053,55989629359646,0,0,0⟩,⟨70625,1390,1470217,736530081697466029,60,9,129994456477962,66885079556621,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx164 : GapPairSpan 7 31 3 1470218 1747902 6 :=
  bk0 bx162 (Tilt.agreeTrim (xs:=[⟨70849,1390,1498937,742285352306174442,0,9,171508225991184,69454733898155,0,0,0⟩,⟨71141,1398,1527319,748028675601977347,0,9,7317481098835,2171065244385,0,0,0⟩,⟨70925,1350,1554749,753377447941633268,0,9,1282972053357192,246405769235132,0,0,0⟩,⟨71128,1350,1581547,758779355277768399,0,9,1324884293455066,119017411142629,0,0,0⟩,⟨71318,1350,1606629,763861274674766811,0,10,31702532979064,21382738336796,0,0,0⟩,⟨71527,1350,1634219,769348785557936674,0,10,75174284016017,42791678753486,0,0,0⟩,⟨71746,1350,1663129,775128568972157664,0,10,121103131572269,55580287409176,0,0,0⟩,⟨71966,1350,1692171,780965378396948869,0,10,167627919961969,58361940868411,0,0,0⟩,⟨71773,1309,1720273,786490842992838593,0,10,1298734322214569,312946895337401,0,0,0⟩,⟨72056,1317,1747901,792075227720622873,0,10,1133510097621008,153670560300266,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx165 : GapPairSpan 7 31 3 1747902 2035138 6 :=
  bk0 bx162 (Tilt.agreeTrim (xs:=[⟨72251,1317,1774287,797415331562709876,0,10,1178381115838226,41144265568799,0,0,0⟩,⟨72370,1309,1801612,802851186197399255,0,11,111965753973054,68411936742294,0,0,0⟩,⟨72583,1309,1830610,808634294181498121,0,11,161819299756972,80972613625797,0,0,0⟩,⟨72889,1317,1860618,814670394999523332,0,0,0,0,0,0,0⟩,⟨73104,1317,1889710,820543014706057324,0,11,46862755696146,12884469047714,0,0,0⟩,⟨72865,1276,1918522,826181101436740757,0,11,1215460914245946,200589256561691,0,0,0⟩,⟨73066,1276,1946593,831848972597921030,0,11,1266772621455870,73408290453094,0,0,0⟩,⟨73269,1276,1974944,837535072065650750,0,0,0,0,0,0,0⟩,⟨73483,1276,2004831,843495772635280030,0,12,52970709892708,27339088960089,0,0,0⟩,⟨73700,1276,2035137,849572613894979255,0,12,108780468552034,43567543692575,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
private theorem bx166 : GapPairSpan 7 31 3 2035138 2318473 6 :=
  bk0 bx162 (Tilt.agreeTrim (xs:=[⟨73913,1276,2064884,855568798585709279,0,12,164036235887153,47083826191303,0,0,0⟩,⟨73740,1244,2094390,861382888280114843,0,12,1116167115728728,194745069653322,0,0,0⟩,⟨73941,1244,2123183,867197998384547855,0,12,1171750263732508,75741989970960,0,0,0⟩,⟨74141,1244,2151833,872957768611083690,0,0,0,0,0,0,0⟩,⟨74353,1244,2182201,879000424133580001,0,0,0,0,0,0,0⟩,⟨74570,1244,2213286,885223655183597418,0,13,32489164406924,13036366452433,0,0,0⟩,⟨74783,1244,2243798,891377706890812898,0,13,92174072317327,26256586747070,0,0,0⟩,⟨69896,850,2280268,896556695174510026,0,13,11478645988825996,1672859921863969,0,0,0⟩,⟨70078,850,2318472,903531015336335881,0,0,0,0,0,0,0⟩]) (by decide +kernel) (by decide +kernel))
theorem plan_pairlin6_7_31 : GapPairPlan 7 31:=by
  intro r hr g hg
  rcases hr with rfl|rfl
  · interval_cases g
    · exact (bk1 (bk1 bx85 bx86) (bk1 bx87 (bk1 bx88 bx89)))
    · exact (bk1 (bk1 bx91 (bk1 bx92 bx93)) (bk1 bx94 (bk1 bx95 bx96)))
    · exact (bk1 (bk1 bx98 (bk1 bx99 bx100)) (bk1 bx101 (bk1 bx102 bx103)))
    · exact (bk1 (bk1 bx105 (bk1 bx106 bx107)) (bk1 bx108 (bk1 bx109 bx110)))
    · exact (bk1 (bk1 bx112 (bk1 bx113 bx114)) (bk1 bx115 (bk1 bx116 bx117)))
    · exact (bk1 (bk1 bx119 (bk1 bx120 bx121)) (bk1 bx122 (bk1 bx123 bx124)))
    · exact (bk1 (bk1 bx126 (bk1 bx127 bx128)) (bk1 bx129 (bk1 bx130 bx131)))
  · interval_cases g
    · exact (bk1 (bk1 bx133 bx134) (bk1 bx135 bx136))
    · exact (bk1 (bk1 bx138 bx139) (bk1 bx140 bx141))
    · exact (bk1 (bk1 bx143 bx144) (bk1 bx145 bx146))
    · exact (bk1 (bk1 bx148 bx149) (bk1 bx150 bx151))
    · exact (bk1 (bk1 bx153 bx154) (bk1 bx155 bx156))
    · exact (bk1 (bk1 bx158 bx159) (bk1 bx160 bx161))
    · exact (bk1 (bk1 bx163 bx164) (bk1 bx165 bx166))
end Aster71.Bevel
end UnitBentmix6_27
