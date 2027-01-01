import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Bentcrop6_15
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- ArcCounting
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/- AsterScaleBridge71 -/
section
/-! The only input for the two generic interpolation spaces is the numerical surplus in each box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
structure TwoSurpluses:Prop where
 one:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   15645492044011918439≤finrank K₀ (vault pin msg 5656 7619 3284 3284 132023 (5656*178295))
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   41266045326362767279728488≤finrank K₀ (vault pin msg 107381 144500 63000 63000 132023 (107381*178295))
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
def long_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) longSum where
 spaces:=tier E ρ fam 107381 144500 63000
 proper:=fun j _=>tier_stage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46272)
  unfold longSum
  rw[mul_div_cancel₀ _ (by decide:(46272:ℚ)≠0)]
  exact_mod_cast hr
def short_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
 spaces:=tier E ρ fam 5656 7619 3284
 proper:=fun j _=>tier_stage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>tier_short ρ fam hdeg j
 lower:=by
  have hr:=(h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46272)
  unfold shortSum
  rw[mul_div_cancel₀ _ (by decide:(46272:ℚ)≠0)]
  exact_mod_cast hr
theorem realized(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023):
  Nonempty (Concrete k fam (fieldJet E ρ fam)):=by
 obtain⟨δ,hd⟩:=natural_exists k E
 obtain⟨B⟩:=fam.basis hdeg
 obtain⟨rate,hr⟩:=Rate.valid B.range
 exact⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
  long_supply h ρ fam hdeg⟩,rfl,sample_base ρ hd,short_supply h ρ fam hdeg⟩⟩
end Aster71.Contact
end
end
end
section
/- AsterLineCut71 -/
section
/-! Trim the unbounded formula along the degree axis. The first correction is a triangle. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def wedge(x:ℤ):ℚ:=
 if 0≤x then (x:ℚ)*(x+1)/2 else 0
theorem line_cut(a b:ℕ):
  (line a b:ℚ)=((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1):=by
 by_cases h:b≤a
 · rw[line_eq h,wedge,ite_eq_right (by omega),add_zero]
 have h₀:line a b=line a a:=by
  unfold line
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  rw[mem_range] at hi hn
  omega
 rw[h₀,line_eq le_rfl,wedge,ite_eq_left (by omega)]
 push_cast
 ring
theorem slice_zero(b:ℕ):slice 0 b=1:=by
 unfold slice
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
   intros;omega
 intro i _ hn
 exact sum_eq_zero fun j _=>by omega
theorem raw_zero(b:ℕ):raw 1 3 0 b=1:=by
 unfold raw
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · simpa only[slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
 intro i _ hn
 exact sum_eq_zero fun j _=>sum_eq_zero fun k _=>by omega
def firstCut(x:ℤ):ℤ:=
 if 0≤x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0
def secondCut(x:ℤ):ℤ:=
 if 0≤x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0
def stair(x:ℤ):ℤ:=if 0≤x then 144*x*(x+1)*(x+2) else 0
theorem stair_diff(x:ℤ):
  (stair x:ℚ)-stair (x-1)=864*wedge x:=by
 rcases lt_trichotomy x 0 with h|rfl|h
 · simp[stair,wedge,h.not_ge,show ¬1≤x by omega]
 · norm_num[stair,wedge]
 simp only[stair,wedge,ite_eq_left h.le,ite_eq_left (show 0≤x-1 by omega)]
 push_cast
 ring
theorem first_diff(x:ℤ):firstCut x-firstCut (x-2)=stair x:=by
 by_cases h:x<0
 · simp[firstCut,stair,h.not_ge,show ¬2≤x by omega]
 by_cases h':x<2
 · interval_cases x<;>decide
 simp only[firstCut,stair,ite_eq_left (show 0≤x by omega),ite_eq_left (show 0≤x-2 by omega),
  show(x-2)%2=x%2 by omega]
 ring
end Aster71.Census
end
end
/- AsterSliceCut71 -/
section
/-! Two periodic corrections give the exact truncated count for a slice. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def rail(x:ℤ):=secondCut x-secondCut (x-1)
theorem start_slice(b:ℕ):
  1=tri 0 b (b%2:ℕ)+((stair (b-1):ℚ)-rail (b-2))/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[tri,stair,rail,secondCut]
 have he:((b:ℤ)-2)%2= ↑(b%2:ℕ):=by omega
 have he':((b:ℤ)-2-1)%2=1-↑(b%2:ℕ):=by omega
 simp only[tri,stair,rail,secondCut,ite_eq_left (show 0≤(b:ℤ)-1 by omega),
  ite_eq_left (show 0≤(b:ℤ)-2 by omega),ite_eq_left (show 0≤(b:ℤ)-2-1 by omega),he,he']
 generalize hq:b%2=r
 push_cast
 ring
theorem slice_cut(a b:ℕ):
  (slice a b:ℚ)=tri a b (b%2:ℕ) +
   ((stair (b-a-1):ℚ)-rail (b-2*(a+1)))/864:=by
 induction a generalizing b with
 | zero=>
  rw[slice_zero,Nat.cast_one,Nat.cast_zero]
  simpa only[Nat.cast_zero,sub_zero,zero_add,mul_one] using start_slice b
 | succ a ih=>
  by_cases hb:b<2
  · rw[slice_eq (by omega),stair,ite_eq_right (by omega),rail,secondCut,
     ite_eq_right (by omega),secondCut,ite_eq_right (by omega)]
    norm_num
  obtain⟨b,rfl⟩:∃t,b=t+2:=⟨b-2,by omega⟩
  rw[slice_step,Nat.cast_add,line_cut,ih,Nat.add_mod_right]
  rw[show((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
   show((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
  unfold tri
  push_cast
  linear_combination -(1/864)*stair_diff ((b:ℤ)-a)
end Aster71.Census
end
end
/- AsterCutBase71 -/
section
/-! The degree-zero boundary of the two-cap formula. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def coefD:ℕ→ℤ
 | 0=>0 | 1=> -22 | 2=>64 | 3=> -54 | 4=>32 | _=>10
def thirdCut(x:ℤ):ℤ:=
 if 0≤x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+coefD (x%6).toNat else 0
def extra(a b:ℤ):=
 firstCut (b-(a+1))-secondCut (b-2*(a+1))+thirdCut (b-3*(a+1))
theorem start_raw(b:ℕ):
  1=portion 0 b (b%6)+(extra 0 b:ℚ)/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[portion,quartic,coefA,coefB,coefC,
    extra,firstCut,secondCut,thirdCut,coefD]
 have he:((b:ℤ)-1)%2= ↑((b%6+1)%2:ℕ):=by omega
 have hf:((b:ℤ)-2)%2= ↑((b%6)%2:ℕ):=by omega
 have hg:((b:ℤ)-3)%3= ↑((b%6)%3:ℕ):=by omega
 have hh:(((b:ℤ)-3)%6).toNat=(b%6+3)%6:=by omega
 simp only[extra,zero_add,mul_one,firstCut,secondCut,thirdCut,
  ite_eq_left (show 0≤(b:ℤ)-1 by omega),ite_eq_left (show 0≤(b:ℤ)-2 by omega),
  ite_eq_left (show 0≤(b:ℤ)-3 by omega),he,hf,hg,hh]
 have hb:b%6<6:=by omega
 generalize b%6=r at hb ⊢
 interval_cases r<;>norm_num[portion,quartic,coefA,coefB,coefC,coefD]<;>ring
theorem extra_diff(a b:ℤ):
  extra (a+1) (b+3)-extra a b=stair (b-a+1)-rail (b-2*a-1):=by
 unfold extra rail
 rw[←first_diff,show b+3-(a+1+1)=b-a+1 by ring,
  show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
  show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
 ring
end Aster71.Census
end
end
/- AsterCutCount71 -/
section
/-! Exact count with arbitrary independent caps, including the thin transverse region. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem raw_cut(a b:ℕ):
  (raw 1 3 a b:ℚ)=portion a b (b%6)+(extra a b:ℚ)/864:=by
 induction a generalizing b with
 | zero=>
  rw[raw_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
  exact start_raw b
 | succ a ih=>
  by_cases hb:b≤a+1
  · rw[raw_eq hb,extra,firstCut,ite_eq_right (by omega),secondCut,
     ite_eq_right (by omega),thirdCut,ite_eq_right (by omega)]
    norm_num
  by_cases hb':b<3
  · obtain rfl:a=0:=by omega
    obtain rfl:b=2:=by omega
    rw[show raw 1 3 (0+1) 2=4 by decide]
    norm_num[portion,quartic,coefA,coefB,coefC,extra,firstCut,secondCut,thirdCut]
  obtain⟨b,rfl⟩:∃t,b=t+3:=⟨b-3,by omega⟩
  rw[raw_step (by decide),Nat.cast_add,slice_cut,ih,show(b+3)%6=(b%6+3)%6 by omega,
   show(b+3)%2=(b%6+3)%2 by omega]
  rw[show((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
   show((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
  have he:=congrArg (Int.cast (R:=ℚ)) (extra_diff (a:ℤ) b)
  simp only[Int.cast_sub] at he
  simp only[Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw[portion_step _ _ _ (by omega)]
  linarith only[he]
end Aster71.Census
end
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem entryLargeVolumeA:Tilt.volume 144500 63000 15903 28475 31807 182707 132145 (107381*178295-0)=5827498989412000103747387025:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeA
theorem entryLargeVolumeB:Tilt.volume 144500 63000 18369 25880 36738 182707 132145 (107381*178295-0)=6062229844563335474388874660:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeB
theorem entryLargeVolumeI:Tilt.volume 144500 63000 15903 25880 31807 182707 132145 (107381*178295-0)=5759751639812612316339608325:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeI
theorem entryLargeVolume:volume 144500 63000 cuttowerLarge 182707 132145 (107381*178295-0)=6129977194162723261796653360:=by
 have h:=volumeSplit 144500 63000 cuttowerLarge 182707 132145 (107381*178295-0)
 rw[show cuttowerLarge.z=15903 from rfl,show cuttowerLarge.zBound=18369 from rfl,
  show cuttowerLarge.p=25880 from rfl,show cuttowerLarge.P=28475 from rfl,
  show cuttowerLarge.r=31807 from rfl,show cuttowerLarge.R=36738 from rfl,
  entryLargeVolumeA,entryLargeVolumeB,entryLargeVolumeI] at h
 exact splitSolve h Kq
theorem entryLarge[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  33065690244343452101843248≤finrank k (vault pin msg 107381 144500 63000 63000 132145 (107381*178295)):=
 facetBound (cutFrame:=cuttowerLarge) pin msg hi Dp nfp3 entryLargeVolume Kq
theorem entrySmallVolumeA:Tilt.volume 7619 3284 840 1481 1680 9622 132145 (5656*178295-0)=2325811942410828329185:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallA
theorem entrySmallVolumeB:Tilt.volume 7619 3284 955 1320 1910 9622 132145 (5656*178295-0)=2387261186445689398195:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallB
theorem entrySmallVolumeI:Tilt.volume 7619 3284 840 1320 1680 9622 132145 (5656*178295-0)=2287037402139724469235:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallI
theorem entrySmallVolume:volume 7619 3284 cuttowerSmall 9622 132145 (5656*178295-0)=2426035726716793258145:=by
 have h:=volumeSplit 7619 3284 cuttowerSmall 9622 132145 (5656*178295-0)
 rw[show cuttowerSmall.z=840 from rfl,show cuttowerSmall.zBound=955 from rfl,
  show cuttowerSmall.p=1320 from rfl,show cuttowerSmall.P=1481 from rfl,
  show cuttowerSmall.r=1680 from rfl,show cuttowerSmall.R=1910 from rfl,
  entrySmallVolumeA,entrySmallVolumeB,entrySmallVolumeI] at h
 exact splitSolve h Kq
theorem entrySmall[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  12403888512239665313≤finrank k (vault pin msg 5656 7619 3284 3284 132145 (5656*178295)):=
 facetBound (cutFrame:=cuttowerSmall) pin msg hi Dp nfp4 entrySmallVolume Kq
end Aster71.Bevel.Tilt.Mix
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
def heightAt(m j:ℕ):=m*178295-46150*j
def tier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 132145 (heightAt m j)
theorem short_row(hf:F∈physical k 7619 3284 3284 132145 n)
  (hn:n≤5656*178295):ShortEq k (toE F):=by
 refine⟨F,10903,5656*178295+50*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem vault_order(hf:F∈vault (grid ρ) (word ρ fam) m a w w 132145 (heightAt m j))
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145)
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<heightAt m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=46150) hz (hdeg hz) Dp (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem tier_stage(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145)(m a w j:ℕ):
  Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j):=by
 refine⟨strata_cap,?_⟩
 intro R hR z hz
 have hs:tier E ρ fam m a w j≤(thick (fieldJet E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_order hF hdeg hz
 exact hs hR
theorem tier_short(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145)(j:ℕ):
  tier E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>vault_order hF hdeg hz⟩
theorem tier_bill(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145)(m a w:ℕ):
  finrank k (vault (grid ρ) (word ρ fam) m a w w 132145 (m*178295)) ≤
   46150*∑j∈range a,finrank E (tier E ρ fam m a w j):=by
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 132145 n))
  (fun j=>finrank E (tier E ρ fam m a w j)) (m*178295) 46150 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def longSum:ℚ:=33065690244343452101843248/46150
def shortSum:ℚ:=12403888512239665313/46150
structure TwoSurpluses:Prop where
 one:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   12403888512239665313≤finrank K₀ (vault pin msg 5656 7619 3284 3284 132145 (5656*178295))
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   33065690244343452101843248≤finrank K₀ (vault pin msg 107381 144500 63000 63000 132145 (107381*178295))
variable[CharP E 2130706433][Infinite E]
def long_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) longSum where
 spaces:=tier E ρ fam 107381 144500 63000
 proper:=fun j _=>tier_stage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46150)
  unfold longSum
  rw[mul_div_cancel₀ _ (by decide:(46150:ℚ)≠0)]
  exact_mod_cast hr
def short_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
 spaces:=tier E ρ fam 5656 7619 3284
 proper:=fun j _=>tier_stage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>tier_short ρ fam hdeg j
 lower:=by
  have hr:=(h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46150)
  unfold shortSum
  rw[mul_div_cancel₀ _ (by decide:(46150:ℚ)≠0)]
  exact_mod_cast hr
theorem verified:TwoSurpluses where
 one:=Bevel.Tilt.Mix.entrySmall
 two:=Bevel.Tilt.Mix.entryLarge
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace Family
variable(f:Family){z y:K}
theorem midFits(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132145)(hz:z∈f.labels):
  Fit 132146 215995 (f.g z*f.missLoc z) (f.missLoc z):=by
 have h:=f.miss_degree hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=hdeg hz
 omega
structure MidBasis extends Duo P1.node f.r univ 132146 where
 d:ℕ
 leftSize:a+d=197145
 rightSize:b=197145+d
 range:d≤18850
 capDegree:∀{z},z∈f.labels→(f.g z).natDegree≤132145
theorem midBasis(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132145):Nonempty f.MidBasis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 132146
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.fits_matches z) (f.midFits hdeg hz)
  (f.fits_matches y) (f.midFits hdeg hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-197145,by omega,by omega,by omega,hdeg⟩⟩
end Family
end Aster71
section
namespace Aster71
structure MidRate where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 surface:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ
namespace MidRate
def wt(r:MidRate)(d:ℕ):=r.x*r.x+2*r.x-d*d
def Good(r:MidRate):Prop:=
  r.lo≤r.hi∧r.hi≤18850 ∧
  31008≤r.x∧r.x≤37223 ∧
  95000≤r.c∧r.c+2≤117879 ∧
  49584≤r.surface∧64000≤r.graph∧r.c≤r.cross ∧
  18850<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<64999 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18850)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18850)+r.lo*r.lo ∧
  64997+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178295+(64997+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(64997+r.hi) ∧
  r.wt r.lo<r.surface*(r.x-18850) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18850) ∧
  (r.c+1)*r.surface+117879<7745500000 ∧
  (r.c+1)*r.graph*r.graph≤571500000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18850)*(r.surface+1240) ∧
  (r.c+1)*(r.surface+1240)≤89000^2∧r.surface≤75417 ∧
  79000*r.surface+(r.c+1)*1380≤6091200000 ∧
  77000*r.surface+(r.c+1)*1510≤77000*75417+1510*100000
instance (r:MidRate):Decidable r.Good:=by unfold Good;infer_instance
def chain:ℕ→ List MidRate→Bool
 | l,[]=>decide (18850<l)
 | l,r :: rs=>decide (r.lo=l∧r.Good) && chain (r.hi+1) rs
theorem from_chain{d l:ℕ}{rs:List MidRate}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18850):
  ∃r:MidRate,r.Good∧r.lo≤d∧d≤r.hi:=by
 induction rs generalizing l with
 | nil=>
  simp[chain] at h
  omega
 | cons r rs ih=>
  rw[chain,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hl,hr⟩,ht⟩
  by_cases h':d≤r.hi
  · exact⟨r,hr,hl.symm ▸ h₁,h'⟩
  · exact ih ht (by omega)
private def table:List MidRate:=[
 ⟨0,162,37223,96562,75417,75504,25680,70880,243454⟩,
 ⟨163,229,37223,96676,75415,75503,25663,71011,243521⟩,
 ⟨230,263,37223,96732,75414,75501,25654,71076,243555⟩,
 ⟨264,299,37223,96791,75413,75500,25644,71145,243591⟩,
 ⟨300,332,37223,96847,75412,75499,25636,71209,243624⟩,
 ⟨333,366,37223,96904,75411,75498,25627,71275,243658⟩,
 ⟨367,400,37223,96960,75410,75497,25618,71340,243692⟩,
 ⟨401,469,37223,97075,75408,75495,25600,71473,243761⟩,
 ⟨470,571,37223,97247,75405,75492,25574,71671,243863⟩,
 ⟨572,775,37223,97591,75399,75486,25522,72067,244067⟩,
 ⟨776,1283,37223,98450,75384,75471,25395,73053,244575⟩,
 ⟨1284,2477,37223,100484,75327,75414,25108,75374,245769⟩,
 ⟨2478,2972,37223,101138,75083,75170,24940,76196,246264⟩,
 ⟨2973,3269,37223,101535,74936,75023,24841,76692,246561⟩,
 ⟨3270,3473,37223,101810,74835,74922,24774,77034,246765⟩,
 ⟨3474,3623,37223,102012,74760,74847,24725,77285,246915⟩,
 ⟨3624,3741,37223,102173,74702,74789,24687,77484,247033⟩,
 ⟨3742,3834,37223,102300,74655,74742,24657,77641,247126⟩,
 ⟨3835,3911,37223,102404,74616,74704,24632,77770,247203⟩,
 ⟨3912,3977,37223,102494,74584,74671,24611,77881,247269⟩,
 ⟨3978,4034,37223,102573,74556,74643,24593,77978,247326⟩,
 ⟨4035,4084,37223,102641,74531,74618,24577,78062,247376⟩,
 ⟨4085,4128,37223,102702,74509,74596,24563,78137,247420⟩,
 ⟨4129,4168,37223,102756,74489,74576,24550,78204,247460⟩,
 ⟨4169,4204,37223,102806,74471,74558,24539,78265,247496⟩,
 ⟨4205,4236,37223,102851,74455,74542,24529,78320,247528⟩,
 ⟨4237,4266,37218,102890,74440,74527,24519,78369,247558⟩,
 ⟨4267,4295,37211,102931,74426,74513,24510,78419,247587⟩,
 ⟨4296,4321,37204,102967,74412,74500,24502,78463,247613⟩,
 ⟨4322,4346,37198,103001,74400,74487,24494,78505,247638⟩,
 ⟨4347,4368,37192,103031,74388,74476,24487,78542,247660⟩,
 ⟨4369,4391,37187,103064,74378,74465,24480,78582,247683⟩,
 ⟨4392,4413,37182,103094,74367,74454,24473,78619,247705⟩,
 ⟨4414,4433,37176,103122,74356,74444,24467,78653,247725⟩,
 ⟨4434,4452,37172,103148,74347,74434,24461,78685,247744⟩,
 ⟨4453,4471,37167,103174,74338,74425,24455,78717,247763⟩,
 ⟨4472,4489,37162,103198,74328,74416,24449,78747,247781⟩,
 ⟨4490,4506,37158,103223,74319,74407,24444,78777,247798⟩,
 ⟨4507,4525,37154,103249,74311,74398,24438,78809,247817⟩,
 ⟨4526,4542,37149,103273,74302,74389,24433,78838,247834⟩,
 ⟨4543,4558,37145,103295,74293,74381,24428,78865,247850⟩,
 ⟨4559,4574,37141,103317,74285,74373,24423,78892,247866⟩,
 ⟨4575,4590,37137,103340,74277,74365,24418,78920,247882⟩,
 ⟨4591,4606,37133,103362,74269,74357,24413,78947,247898⟩,
 ⟨4607,4623,37129,103386,74261,74349,24408,78976,247915⟩,
 ⟨4624,4641,37125,103410,74253,74340,24402,79006,247933⟩,
 ⟨4642,4658,37120,103434,74244,74331,24397,79035,247950⟩,
 ⟨4659,4677,37116,103460,74235,74322,24391,79067,247969⟩,
 ⟨4678,4696,37111,103486,74225,74313,24385,79099,247988⟩,
 ⟨4697,4715,37106,103513,74215,74303,24379,79132,248007⟩,
 ⟨4716,4735,37101,103541,74206,74293,24373,79166,248027⟩,
 ⟨4736,4755,37096,103569,74195,74283,24367,79200,248047⟩,
 ⟨4756,4774,37091,103595,74185,74273,24361,79232,248066⟩,
 ⟨4775,4794,37086,103624,74175,74263,24355,79267,248086⟩,
 ⟨4795,4817,37080,103656,74164,74252,24348,79306,248109⟩,
 ⟨4818,4840,37074,103688,74152,74240,24341,79345,248132⟩,
 ⟨4841,4865,37068,103723,74140,74228,24333,79388,248157⟩,
 ⟨4866,4891,37062,103759,74127,74215,24325,79432,248183⟩,
 ⟨4892,4918,37055,103797,74113,74201,24317,79478,248210⟩,
 ⟨4919,4948,37047,103839,74098,74186,24308,79529,248240⟩,
 ⟨4949,4980,37039,103883,74082,74170,24298,79583,248272⟩,
 ⟨4981,5014,37031,103932,74065,74153,24288,79642,248306⟩,
 ⟨5015,5053,37021,103986,74046,74134,24276,79708,248345⟩,
 ⟨5054,5096,37010,104047,74024,74112,24263,79782,248388⟩,
 ⟨5097,5143,36998,104114,74000,74088,24249,79863,248435⟩,
 ⟨5144,5196,36985,104188,73974,74062,24233,79953,248488⟩,
 ⟨5197,5256,36970,104273,73943,74032,24215,80056,248548⟩,
 ⟨5257,5324,36953,104370,73909,73997,24195,80173,248616⟩,
 ⟨5325,5403,36933,104481,73869,73958,24171,80308,248695⟩,
 ⟨5404,5495,36909,104612,73822,73911,24144,80466,248787⟩,
 ⟨5496,5607,36882,104772,73767,73855,24111,80659,248899⟩,
 ⟨5608,5744,36847,104968,73698,73786,24071,80895,249036⟩,
 ⟨5745,5916,36804,105214,73611,73700,24021,81191,249208⟩,
 ⟨5917,6053,36748,105378,73499,73589,23972,81404,249345⟩,
 ⟨6054,6166,36702,105511,73407,73497,23931,81578,249458⟩,
 ⟨6167,6258,36663,105620,73330,73420,23898,81720,249550⟩,
 ⟨6259,6336,36631,105713,73266,73356,23870,81841,249628⟩,
 ⟨6337,6404,36603,105795,73210,73301,23846,81947,249696⟩,
 ⟨6405,6463,36579,105865,73162,73252,23825,82038,249755⟩,
 ⟨6464,6514,36558,105926,73119,73209,23807,82117,249806⟩,
 ⟨6515,6559,36539,105980,73081,73172,23791,82187,249851⟩,
 ⟨6560,6599,36522,106029,73048,73139,23777,82250,249891⟩,
 ⟨6600,6636,36507,106073,73018,73109,23764,82307,249928⟩,
 ⟨6637,6670,36493,106114,72990,73081,23752,82360,249962⟩,
 ⟨6671,6701,36481,106151,72965,73056,23741,82408,249993⟩,
 ⟨6702,6728,36469,106185,72941,73032,23732,82451,250020⟩,
 ⟨6729,6753,36459,106215,72921,73012,23723,82490,250045⟩,
 ⟨6754,6775,36449,106240,72902,72992,23715,82523,250067⟩,
 ⟨6776,6796,36441,106267,72885,72976,23708,82557,250088⟩,
 ⟨6797,6816,36432,106291,72868,72959,23701,82588,250108⟩,
 ⟨6817,6835,36425,106314,72853,72944,23694,82618,250127⟩,
 ⟨6836,6853,36417,106336,72838,72929,23688,82646,250145⟩,
 ⟨6854,6870,36410,106356,72824,72915,23682,82672,250162⟩,
 ⟨6871,6885,36404,106375,72811,72902,23677,82696,250177⟩,
 ⟨6886,6899,36398,106392,72799,72890,23672,82718,250191⟩,
 ⟨6900,6913,36392,106408,72788,72879,23667,82739,250205⟩,
 ⟨6914,6925,36387,106423,72777,72868,23663,82758,250217⟩,
 ⟨6926,6937,36382,106438,72768,72859,23659,82777,250229⟩,
 ⟨6938,6948,36377,106451,72758,72849,23655,82794,250240⟩,
 ⟨6949,6960,36373,106466,72749,72841,23651,82813,250252⟩,
 ⟨6961,6971,36368,106479,72740,72831,23647,82830,250263⟩,
 ⟨6972,6980,36364,106490,72731,72822,23644,82844,250272⟩,
 ⟨6981,6989,36360,106502,72724,72815,23641,82859,250281⟩,
 ⟨6990,6998,36357,106513,72717,72808,23638,82873,250290⟩,
 ⟨6999,7006,36353,106522,72710,72801,23635,82885,250298⟩,
 ⟨7007,7014,36350,106531,72703,72795,23632,82897,250306⟩,
 ⟨7015,7021,36347,106541,72697,72788,23630,82909,250313⟩,
 ⟨7022,7029,36344,106550,72691,72783,23627,82921,250321⟩,
 ⟨7030,7035,36341,106558,72685,72776,23625,82931,250327⟩,
 ⟨7036,7041,36338,106565,72680,72771,23623,82940,250333⟩,
 ⟨7042,7047,36336,106573,72675,72767,23621,82950,250339⟩,
 ⟨7048,7053,36333,106580,72670,72762,23619,82959,250345⟩,
 ⟨7054,7059,36331,106588,72665,72757,23617,82969,250351⟩,
 ⟨7060,7064,36329,106593,72661,72752,23615,82976,250356⟩,
 ⟨7065,7070,36327,106601,72657,72748,23613,82986,250362⟩,
 ⟨7071,7076,36324,106608,72652,72743,23611,82995,250368⟩,
 ⟨7077,7081,36322,106613,72647,72738,23609,83002,250373⟩,
 ⟨7082,7087,36320,106621,72643,72734,23607,83012,250379⟩,
 ⟨7088,7092,36317,106626,72638,72729,23605,83019,250384⟩,
 ⟨7093,7096,36315,106632,72634,72725,23604,83026,250388⟩,
 ⟨7097,7101,36314,106638,72631,72722,23602,83034,250393⟩,
 ⟨7102,7105,36312,106644,72627,72718,23601,83041,250397⟩,
 ⟨7106,7110,36310,106649,72623,72715,23599,83048,250402⟩,
 ⟨7111,7114,36308,106655,72619,72711,23598,83055,250406⟩,
 ⟨7115,7119,36306,106660,72616,72708,23596,83062,250411⟩,
 ⟨7120,7123,36304,106666,72612,72704,23595,83069,250415⟩,
 ⟨7124,7127,36303,106669,72609,72700,23593,83074,250419⟩,
 ⟨7128,7131,36301,106675,72605,72697,23592,83081,250423⟩,
 ⟨7132,7134,36299,106679,72602,72694,23591,83086,250426⟩,
 ⟨7135,7137,36298,106683,72600,72691,23590,83091,250429⟩,
 ⟨7138,7142,36297,106689,72597,72689,23588,83099,250434⟩,
 ⟨7143,7146,36295,106694,72593,72685,23587,83105,250438⟩,
 ⟨7147,7149,36293,106698,72590,72682,23586,83110,250441⟩,
 ⟨7150,7154,36292,106703,72587,72679,23584,83117,250446⟩,
 ⟨7155,7158,36290,106709,72583,72675,23583,83124,250450⟩,
 ⟨7159,7162,36288,106714,72580,72672,23581,83131,250454⟩,
 ⟨7163,7166,36287,106718,72577,72668,23580,83136,250458⟩,
 ⟨7167,7169,36285,106722,72573,72665,23579,83141,250461⟩,
 ⟨7170,7172,36284,106726,72571,72663,23578,83146,250464⟩,
 ⟨7173,7175,36282,106730,72568,72660,23577,83151,250467⟩,
 ⟨7176,7178,36281,106734,72566,72658,23576,83156,250470⟩,
 ⟨7179,7181,36280,106737,72563,72655,23575,83160,250473⟩,
 ⟨7182,7184,36279,106741,72561,72653,23574,83165,250476⟩,
 ⟨7185,7186,36278,106742,72559,72650,23573,83167,250478⟩,
 ⟨7187,7189,36277,106746,72557,72649,23572,83172,250481⟩,
 ⟨7190,7193,36275,106752,72554,72646,23571,83179,250485⟩,
 ⟨7194,7196,36274,106756,72551,72643,23570,83184,250488⟩,
 ⟨7197,7198,36273,106758,72549,72640,23569,83187,250490⟩,
 ⟨7199,7201,36272,106761,72547,72639,23568,83191,250493⟩,
 ⟨7202,7204,36271,106765,72545,72636,23567,83196,250496⟩,
 ⟨7205,7207,36269,106769,72542,72634,23566,83201,250499⟩,
 ⟨7208,7209,36268,106770,72540,72631,23565,83203,250501⟩,
 ⟨7210,7212,36267,106774,72538,72630,23564,83208,250504⟩,
 ⟨7213,7216,36266,106780,72535,72627,23563,83215,250508⟩,
 ⟨7217,7219,36264,106784,72532,72624,23562,83220,250511⟩,
 ⟨7220,7221,36263,106785,72530,72621,23561,83222,250513⟩,
 ⟨7222,7224,36262,106789,72528,72620,23560,83227,250516⟩,
 ⟨7225,7228,36261,106795,72525,72617,23559,83234,250520⟩,
 ⟨7229,7231,36259,106799,72522,72614,23558,83239,250523⟩,
 ⟨7232,7233,36258,106801,72520,72612,23557,83242,250525⟩,
 ⟨7234,7236,36257,106804,72518,72610,23556,83246,250528⟩,
 ⟨7237,7239,36256,106808,72515,72607,23555,83251,250531⟩,
 ⟨7240,7242,36255,106812,72513,72605,23554,83256,250534⟩,
 ⟨7243,7245,36253,106816,72510,72602,23553,83261,250537⟩,
 ⟨7246,7248,36252,106819,72508,72600,23552,83265,250540⟩,
 ⟨7249,7251,36251,106823,72505,72597,23551,83270,250543⟩,
 ⟨7252,7254,36250,106827,72503,72595,23550,83275,250546⟩,
 ⟨7255,7257,36248,106831,72500,72592,23549,83280,250549⟩,
 ⟨7258,7259,36247,106832,72498,72590,23548,83282,250551⟩,
 ⟨7260,7262,36246,106836,72496,72588,23547,83287,250554⟩,
 ⟨7263,7265,36245,106840,72494,72586,23546,83292,250557⟩,
 ⟨7266,7268,36244,106843,72491,72583,23545,83296,250560⟩,
 ⟨7269,7271,36243,106847,72489,72581,23544,83301,250563⟩,
 ⟨7272,7274,36241,106851,72486,72578,23543,83306,250566⟩,
 ⟨7275,7277,36240,106855,72484,72576,23542,83311,250569⟩,
 ⟨7278,7280,36239,106859,72481,72573,23541,83316,250572⟩,
 ⟨7281,7283,36238,106862,72479,72571,23540,83320,250575⟩,
 ⟨7284,7286,36236,106866,72476,72568,23539,83325,250578⟩,
 ⟨7287,7289,36235,106870,72474,72566,23538,83330,250581⟩,
 ⟨7290,7292,36234,106874,72471,72563,23537,83335,250584⟩,
 ⟨7293,7295,36233,106877,72469,72561,23536,83339,250587⟩,
 ⟨7296,7298,36231,106881,72466,72558,23535,83344,250590⟩,
 ⟨7299,7300,36230,106883,72464,72556,23534,83347,250592⟩,
 ⟨7301,7303,36229,106886,72462,72554,23533,83351,250595⟩,
 ⟨7304,7306,36228,106890,72459,72552,23532,83356,250598⟩,
 ⟨7307,7309,36227,106894,72457,72549,23531,83361,250601⟩,
 ⟨7310,7312,36225,106898,72454,72547,23530,83366,250604⟩,
 ⟨7313,7315,36224,106901,72452,72544,23529,83370,250607⟩,
 ⟨7316,7318,36223,106905,72449,72541,23528,83375,250610⟩,
 ⟨7319,7321,36222,106909,72447,72539,23527,83380,250613⟩,
 ⟨7322,7324,36220,106913,72444,72536,23526,83385,250616⟩,
 ⟨7325,7327,36219,106917,72442,72534,23525,83390,250619⟩,
 ⟨7328,7330,36218,106920,72439,72531,23524,83394,250622⟩,
 ⟨7331,7333,36217,106924,72437,72529,23523,83399,250625⟩,
 ⟨7334,7336,36215,106928,72434,72526,23522,83404,250628⟩,
 ⟨7337,7339,36214,106932,72432,72524,23521,83409,250631⟩,
 ⟨7340,7342,36213,106935,72429,72521,23520,83413,250634⟩,
 ⟨7343,7345,36212,106939,72427,72519,23519,83418,250637⟩,
 ⟨7346,7348,36210,106943,72424,72516,23518,83423,250640⟩,
 ⟨7349,7350,36209,106944,72422,72514,23517,83425,250642⟩,
 ⟨7351,7353,36208,106948,72420,72512,23516,83430,250645⟩,
 ⟨7354,7357,36207,106954,72417,72509,23515,83437,250649⟩,
 ⟨7358,7360,36205,106958,72414,72506,23514,83442,250652⟩,
 ⟨7361,7363,36204,106962,72411,72504,23513,83447,250655⟩,
 ⟨7364,7366,36203,106966,72409,72501,23512,83452,250658⟩,
 ⟨7367,7369,36201,106969,72406,72498,23511,83456,250661⟩,
 ⟨7370,7372,36200,106973,72404,72496,23510,83461,250664⟩,
 ⟨7373,7375,36199,106977,72401,72493,23509,83466,250667⟩,
 ⟨7376,7377,36198,106978,72399,72491,23508,83468,250669⟩,
 ⟨7378,7380,36197,106982,72397,72489,23507,83473,250672⟩,
 ⟨7381,7384,36195,106988,72394,72487,23506,83480,250676⟩,
 ⟨7385,7387,36194,106992,72391,72483,23505,83485,250679⟩,
 ⟨7388,7392,36192,106997,72388,72481,23503,83492,250684⟩,
 ⟨7393,7396,36190,107003,72384,72476,23502,83499,250688⟩,
 ⟨7397,7400,36189,107007,72381,72473,23500,83505,250692⟩,
 ⟨7401,7404,36187,107012,72377,72470,23499,83511,250696⟩,
 ⟨7405,7407,36185,107016,72374,72466,23498,83516,250699⟩,
 ⟨7408,7411,36184,107022,72371,72464,23497,83523,250703⟩,
 ⟨7412,7415,36182,107025,72368,72460,23495,83528,250707⟩,
 ⟨7416,7419,36180,107031,72364,72457,23494,83535,250711⟩,
 ⟨7420,7424,36179,107037,72361,72453,23492,83543,250716⟩,
 ⟨7425,7428,36177,107042,72357,72449,23491,83549,250720⟩,
 ⟨7429,7433,36175,107048,72353,72446,23489,83557,250725⟩,
 ⟨7434,7437,36173,107054,72349,72441,23488,83564,250729⟩,
 ⟨7438,7442,36171,107059,72346,72438,23486,83571,250734⟩,
 ⟨7443,7446,36169,107065,72341,72434,23485,83578,250738⟩,
 ⟨7447,7451,36167,107070,72338,72430,23483,83585,250743⟩,
 ⟨7452,7456,36165,107077,72334,72426,23481,83594,250748⟩,
 ⟨7457,7461,36163,107084,72329,72422,23480,83602,250753⟩,
 ⟨7462,7466,36161,107089,72325,72417,23478,83609,250758⟩,
 ⟨7467,7471,36159,107094,72321,72413,23476,83616,250763⟩,
 ⟨7472,7476,36156,107103,72316,72409,23475,83626,250768⟩,
 ⟨7477,7481,36154,107108,72312,72404,23473,83633,250773⟩,
 ⟨7482,7487,36152,107115,72308,72400,23471,83642,250779⟩,
 ⟨7488,7492,36150,107121,72303,72395,23469,83650,250784⟩,
 ⟨7493,7499,36147,107130,72298,72391,23467,83661,250791⟩,
 ⟨7500,7505,36144,107138,72292,72385,23465,83671,250797⟩,
 ⟨7506,7511,36142,107146,72287,72379,23463,83681,250803⟩,
 ⟨7512,7517,36139,107153,72282,72374,23461,83690,250809⟩,
 ⟨7518,7523,36136,107161,72276,72369,23459,83700,250815⟩,
 ⟨7524,7531,36134,107170,72271,72364,23456,83712,250823⟩,
 ⟨7532,7538,36130,107179,72264,72357,23454,83723,250830⟩,
 ⟨7539,7546,36127,107188,72258,72351,23451,83735,250838⟩,
 ⟨7547,7555,36124,107200,72251,72344,23448,83750,250847⟩,
 ⟨7556,7564,36120,107211,72243,72336,23445,83764,250856⟩,
 ⟨7565,7573,36116,107222,72235,72328,23442,83778,250865⟩,
 ⟨7574,7582,36112,107234,72228,72320,23439,83793,250874⟩,
 ⟨7583,7591,36108,107245,72220,72312,23436,83807,250883⟩,
 ⟨7592,7600,36104,107256,72212,72304,23433,83821,250892⟩,
 ⟨7601,7609,36100,107267,72204,72297,23430,83835,250901⟩,
 ⟨7610,7620,36096,107280,72196,72289,23426,83852,250912⟩,
 ⟨7621,7632,36091,107296,72186,72279,23422,83872,250924⟩,
 ⟨7633,7644,36086,107310,72176,72268,23418,83890,250936⟩,
 ⟨7645,7656,36081,107325,72165,72258,23414,83909,250948⟩,
 ⟨7657,7669,36075,107343,72154,72247,23410,83931,250961⟩,
 ⟨7670,7683,36070,107359,72143,72236,23405,83952,250975⟩,
 ⟨7684,7698,36063,107378,72130,72223,23400,83976,250990⟩,
 ⟨7699,7714,36057,107399,72117,72210,23395,84002,251006⟩,
 ⟨7715,7732,36049,107421,72102,72195,23389,84030,251024⟩,
 ⟨7733,7750,36041,107444,72086,72179,23383,84059,251042⟩,
 ⟨7751,7769,36033,107469,72070,72163,23377,84090,251061⟩,
 ⟨7770,7789,36025,107493,72053,72146,23370,84121,251081⟩,
 ⟨7790,7811,36016,107521,72035,72128,23363,84156,251103⟩,
 ⟨7812,7835,36006,107551,72015,72108,23355,84194,251127⟩,
 ⟨7836,7861,35995,107583,71993,72086,23346,84235,251153⟩,
 ⟨7862,7889,35983,107619,71969,72062,23337,84280,251181⟩,
 ⟨7890,7919,35970,107656,71943,72037,23327,84327,251211⟩,
 ⟨7920,7952,35956,107698,71916,72009,23316,84380,251244⟩,
 ⟨7953,7989,35941,107745,71885,71979,23304,84439,251281⟩,
 ⟨7990,8030,35923,107798,71850,71944,23291,84505,251322⟩,
 ⟨8031,8075,35904,107855,71812,71906,23276,84577,251367⟩,
 ⟨8076,8126,35883,107918,71769,71863,23259,84657,251418⟩,
 ⟨8127,8183,35859,107992,71721,71815,23241,84749,251475⟩,
 ⟨8184,8247,35831,108073,71666,71760,23220,84851,251539⟩,
 ⟨8248,8321,35800,108168,71604,71699,23196,84970,251613⟩,
 ⟨8322,8405,35764,108275,71533,71626,23169,85104,251697⟩,
 ⟨8406,8500,35723,108395,71453,71543,23138,85255,251792⟩,
 ⟨8501,8611,35675,108536,71361,71448,23102,85432,251903⟩,
 ⟨8612,8739,35618,108700,71253,71336,23061,85637,252031⟩,
 ⟨8740,8892,35552,108896,71125,71203,23012,85882,252184⟩,
 ⟨8893,9077,35471,109136,70969,71042,22954,86180,252369⟩,
 ⟨9078,9306,35371,109433,70776,70842,22882,86549,252598⟩,
 ⟨9307,9596,35243,109814,70530,70587,22793,87019,252888⟩,
 ⟨9597,9979,35075,110320,70207,70252,22677,87641,253271⟩,
 ⟨9980,10505,34842,111026,69761,69788,22522,88502,253797⟩,
 ⟨10506,11271,34501,112075,69108,69109,22305,89768,254563⟩,
 ⟨11272,12485,33959,113780,68072,68028,21980,91798,255777⟩,
 ⟨12486,13500,32973,114626,66195,66062,21537,93087,256792⟩,
 ⟨13501,14816,32006,117877,64371,64136,21071,96804,262144⟩,
 ⟨14817,15704,31008,117876,61519,64000,20582,97292,262144⟩,
 ⟨15705,16344,31008,117877,59289,64000,20230,97645,262144⟩,
 ⟨16345,16824,31008,117877,57602,64000,19966,97909,262144⟩,
 ⟨16825,17194,31008,117876,56293,64000,19762,98112,262144⟩,
 ⟨17195,17485,31008,117877,55257,64000,19602,98273,262144⟩,
 ⟨17486,17718,31008,117877,54427,64000,19474,98401,262144⟩,
 ⟨17719,17907,31008,117877,53753,64000,19370,98505,262144⟩,
 ⟨17908,18061,31008,117877,53199,64000,19285,98590,262144⟩,
 ⟨18062,18188,31008,117876,52743,64000,19215,98659,262144⟩,
 ⟨18189,18292,31008,117877,52365,64000,19158,98717,262144⟩,
 ⟨18293,18379,31008,117877,52053,64000,19110,98765,262144⟩,
 ⟨18380,18452,31008,117877,51790,64000,19070,98805,262144⟩,
 ⟨18453,18513,31008,117876,51569,64000,19036,98838,262144⟩,
 ⟨18514,18564,31008,117876,51383,64000,19008,98866,262144⟩,
 ⟨18565,18608,31008,117877,51228,64000,18984,98891,262144⟩,
 ⟨18609,18644,31008,117876,51093,64000,18964,98910,262144⟩,
 ⟨18645,18675,31008,117876,50983,64000,18947,98927,262144⟩,
 ⟨18676,18702,31008,117876,50888,64000,18932,98942,262144⟩,
 ⟨18703,18724,31008,117876,50805,64000,18920,98954,262144⟩,
 ⟨18725,18742,31008,117876,50737,64000,18910,98964,262144⟩,
 ⟨18743,18759,31008,117877,50682,64000,18901,98974,262144⟩,
 ⟨18760,18773,31008,117876,50629,64000,18893,98981,262144⟩,
 ⟨18774,18784,31008,117876,50586,64000,18887,98987,262144⟩,
 ⟨18785,18795,31008,117876,50552,64000,18881,98993,262144⟩,
 ⟨18796,18804,31008,117876,50518,64000,18876,98998,262144⟩,
 ⟨18805,18811,31008,117876,50490,64000,18872,99002,262144⟩,
 ⟨18812,18817,31008,117877,50469,64000,18869,99006,262144⟩,
 ⟨18818,18822,31008,117876,50450,64000,18866,99008,262144⟩,
 ⟨18823,18826,31008,117877,50435,64000,18864,99011,262144⟩,
 ⟨18827,18830,31008,117877,50422,64000,18862,99013,262144⟩,
 ⟨18831,18833,31008,117876,50410,64000,18860,99014,262144⟩,
 ⟨18834,18837,31008,117877,50400,64000,18858,99017,262144⟩,
 ⟨18838,18839,31008,117877,50388,64000,18857,99018,262144⟩,
 ⟨18840,18841,31008,117877,50382,64000,18856,99019,262144⟩,
 ⟨18842,18842,31008,117876,50376,64000,18855,99019,262144⟩,
 ⟨18843,18844,31008,117876,50373,64000,18854,99020,262144⟩,
 ⟨18845,18846,31008,117877,50366,64000,18853,99022,262144⟩,
 ⟨18847,18848,31008,117877,50360,64000,18852,99023,262144⟩,
 ⟨18849,18850,31008,117877,50354,64000,18851,99024,262144⟩]
set_option maxHeartbeats 16000000 in
private theorem table_ok:chain 0 table=true:=by decide+kernel
theorem exists_good{d:ℕ}(hd:d≤18850):
  ∃r:MidRate,r.Good∧r.lo≤d∧d≤r.hi:=
 from_chain table_ok (Nat.zero_le d) hd
structure Valid(r:MidRate) (d:ℕ):Prop where
 good:r.Good
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18850):∃r:MidRate,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=exists_good hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:MidRate}{d:ℕ}(h:r.Valid d)
include h in
theorem bounds:
  d≤18850∧31008≤r.x∧r.x≤37223 ∧
  95000≤r.c∧r.c+1≤117879∧49584≤r.surface∧64000≤r.graph ∧
  18850<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<64999 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem tight:r.c+2≤117879:=h.good.2.2.2.2.2.1
include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost:r.wt d+21000000≤(r.x-18850)*(r.surface+1240):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 exact(Nat.add_le_add_right hw _).trans hp.1
include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem pole_product:(r.c+1)*(r.surface+1240)≤89000^2:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.1
include h in
theorem ceiling:r.surface≤75417:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.1
include h in
theorem joint_price:79000*r.surface+(r.c+1)*1380≤6091200000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.1
include h in
theorem shield:77000*r.surface+(r.c+1)*1510≤77000*75417+1510*100000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.2
include h in
theorem charges:
  r.wt d<r.surface*(r.x-18850) ∧
  r.wt d+1600010≤r.graph*(r.x-18850) ∧
  (r.c+1)*r.surface+117879<7745500000 ∧
  (r.c+1)*r.graph*r.graph≤571500000000000 ∧
  (r.x+d+2)*1000000+r.wt d≤51000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 have hr:r.x+d+2≤r.x+r.hi+2:=
  Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
 exact⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
  (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩
include h in
theorem determinant{y:ℕ}(ha:r.alpha≤y)(hb:y≤r.beta):
  y*y+2*y+10≤r.c*(y-18850)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18850+r.c*(y-18850)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18850+r.c*(r.alpha-18850)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 omega
end Valid
end MidRate
end Aster71
end
/- AsterMiss71 -/
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.MidRate
private theorem interpolate_price{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]
namespace Valid
variable{r:MidRate}{d:ℕ}(h:r.Valid d)
include h in
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem adjusted_cross{n μ u δ:ℝ}
  (hu:u≤64999+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178295+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178295+(64997+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243292:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤64997+(r.hi:ℝ):=by
  have hd:(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[hu,hd]
 have hx:=mul_le_mul_of_nonneg_right hl hδ
 rcases le_or_gt μ (1/3) with hm|hm
 · have hb:=hbulk (h.right.trans hsmall) hm
   have h₁:=mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
   have h₂:=mul_le_mul_of_nonneg_right hb hμ
   have h₃:=mul_le_mul_of_nonneg_right ha hμ
   have h₄:=mul_le_mul_of_nonneg_right hm hδ
   have h₅:=congrArg (fun v:ℝ=>v*μ) hc
   linarith only[h₁,h₂,h₃,h₄,h₅,hx,hδ]
 · have hh:(r.hi:ℝ)≤13500:=by exact_mod_cast hsmall
   linarith only[ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]
include h in
theorem miss{μ h':ℝ}
  (hmax:h'≤64999+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-64997≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(64997:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(64997:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(64997+r.hi):=by
  exact_mod_cast hp
 have hfinal:=interpolate_price (u:=(r.alpha:ℝ)) (t:=64995) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]
include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤64999+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18850+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-64998)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.bounds
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have hdet:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18850:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast hdet
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.miss hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]
end Valid
end Aster71.MidRate
end
end
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
abbrev midLongSum:ℚ:=Contact.Entry.longSum
abbrev midShortSum:ℚ:=Contact.Entry.shortSum
structure MidSetup(f:Family) (y:K→ Coord→E) where
 basis:f.MidBasis
 rate:MidRate
 rates:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:JetData f ι base d y f.labels 3 2130706433
 supply:Supply f.labels y 144500 63000 144500 (fun _ _=>True) midLongSum
structure MidConcrete(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends MidSetup f y where
 base_eq:base=algebraMap (Polynomial k) E Polynomial.X
 properties:PhysicalBase k d ι 2130706433
 supply':Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) midShortSum
theorem MidConcrete.jets_at(g:MidConcrete k f y)(hS:S⊆f.labels):
  JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.base_eq]
 exact g.jets.sub hS le_rfl
end Aster71.Layers
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
theorem realized(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145):
  Nonempty (MidConcrete k fam (fieldJet E ρ fam)):=by
 obtain⟨δ,hd⟩:=natural_exists k E
 obtain⟨B⟩:=fam.midBasis hdeg
 obtain⟨rate,hr⟩:=MidRate.valid B.range
 exact⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
  long_supply verified ρ fam hdeg⟩,rfl,sample_base ρ hd,short_supply verified ρ fam hdeg⟩⟩
end Aster71.Contact.Entry
end
end
section
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterNewton71 -/
section
/-! Sum any sequence with vanishing fifth differences from just five samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def Fourth(n:ℕ)(f:ℕ→ℤ):=
 ∀i:ℕ,i+5<n→f (i+5)+10*f (i+3)+5*f (i+1) =
   f i+5*f (i+4)+10*f (i+2)
def interp(a b c d e p q r s t:ℤ):ℤ:=
 a*p+b*(q-p)+c*(r-2*q+p)+d*(s-3*r+3*q-p)+e*(t-4*s+6*r-4*q+p)
def mid(n:ℕ)(f:ℕ→ℤ):=
 interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)
theorem mid_succ{f:ℕ→ℤ}(h:Fourth (n+1) f):
  mid (n+1) f=mid n (fun i=>f (i+1))+f 0:=by
 have he:(n.choose 5:ℤ)*(f 5+10*f 3+5*f 1-(f 0+5*f 4+10*f 2))=0:=by
  by_cases hn:5≤n
  · rw[h 0 (by omega),sub_self,mul_zero]
  rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
 unfold mid interp
 simp only[show ∀i,(n+1).choose (i+1)=n.choose i+n.choose (i+1) from
  fun i=>Nat.choose_succ_succ' n i,Nat.choose_one_right]
 push_cast
 linear_combination -he
theorem mid_eq{f:ℕ→ℤ}(h:Fourth n f):
  mid n f= ∑i∈range n,f i:=by
 induction n generalizing f with
 | zero=>simp[mid,interp]
 | succ n ih=>
  rw[mid_succ h,sum_range_succ',ih]
  intro i hi
  simpa only[Nat.add_right_comm _ 1] using h (i+1) (by omega)
end Aster71.Census
end
end
/- AsterSeries71 -/
section
/-! An integer-pair evaluator for sums over polynomial progressions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
abbrev PairN:=ℕ×ℕ
def amt(x:PairN):ℤ:=(x.1:ℤ)-x.2
def flipN(x:PairN):PairN:=(x.2,x.1)
def plusN(x y:PairN):PairN:=(x.1+y.1,x.2+y.2)
def timesN(x y:PairN):PairN:=(x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def totalN(f:ℕ→ PairN):ℕ→ PairN
 | 0=>(0,0)
 | n+1=>plusN (totalN f n) (f n)
theorem amt_flip(x:PairN):amt (flipN x)= -amt x:=by
 unfold amt flipN;dsimp only;ring
theorem amt_plus(x y:PairN):amt (plusN x y)=amt x+amt y:=by
 unfold amt plusN;dsimp only;push_cast;ring
theorem amt_times(x y:PairN):amt (timesN x y)=amt x*amt y:=by
 unfold amt timesN;dsimp only;push_cast;ring
theorem amt_total(f:ℕ→ PairN)(n:ℕ):
  amt (totalN f n)= ∑i∈range n,amt (f i):=by
 induction n with
 | zero=>simp[totalN,amt]
 | succ n ih=>rw[totalN,amt_plus,ih,sum_range_succ]
def bin(n k:ℕ):=n.descFactorial k/k.factorial
def series(n:ℕ)(f:ℕ→ PairN):PairN:=
 if n=0 then (0,0) else
 let b:=bin n 2
 let c:=bin n 3
 let d:=bin n 4
 let e:=bin n 5
 plusN (timesN (n+c+e,b+d) (f 0))
  (plusN (timesN (b+3*d,2*c+4*e) (f 1))
   (plusN (timesN (c+6*e,3*d) (f 2))
    (plusN (timesN (d,4*e) (f 3)) (timesN (e,0) (f 4)))))
theorem amt_series{f:ℕ→ PairN}(h:Fourth n (fun i=>amt (f i))):
  amt (series n f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[series,amt]
 rw[series,ite_eq_right hn,←mid_eq h]
 simp only[amt_plus,amt_times,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
 unfold amt
 push_cast
 ring
end Aster71.Census
end
end
/- AsterLane71 -/
section
/-! Split an arbitrary finite interval by periods, then use the five-sample formula in each residue. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def lane(n m r:ℕ):=(n+m-1-r)/m
theorem lane_lt(hm:0< m):j<lane n m r↔r+m*j<n:=by
 change j+1≤(n+m-1-r)/m↔_
 rw[Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
 omega
theorem by_lane{M:Type} [AddCommMonoid M](hm:0< m)(f:ℕ→M)(n:ℕ):
  ∑r∈range m,∑j∈range (lane n m r),f (r+m*j)= ∑i∈range n,f i:=by
 rw[sum_sigma']
 refine sum_bij' (fun x _=>x.1+m*x.2) (fun i _=>⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
 · intro x hx
   exact mem_range.mpr ((lane_lt hm).mp (mem_range.mp (mem_sigma.mp hx).2))
 · intro i hi
   exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
    ((lane_lt hm).mpr (by rw[Nat.mod_add_div];exact mem_range.mp hi))⟩
 · rintro ⟨r,j⟩ hx
   have hr:r< m:=mem_range.mp (mem_sigma.mp hx).1
   dsimp only
   rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hr,zero_add]
 · exact fun i _=>Nat.mod_add_div i m
 exact fun _ _=>rfl
def grouped(n m:ℕ)(f:ℕ→ PairN):=
 if n=0 then (0,0) else
  totalN (fun r=>series (lane n m r) (fun i=>f (r+m*i))) m
theorem amt_grouped{f:ℕ→ PairN}(hm:0< m)
  (h:∀r:ℕ,r< m→Fourth (lane n m r) (fun i=>amt (f (r+m*i)))):
  amt (grouped n m f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[grouped,amt]
 rw[grouped,ite_eq_right hn,amt_total,←by_lane hm (fun i=>amt (f i)) n]
 exact sum_congr rfl fun r hr=>amt_series (h r (mem_range.mp hr))
end Aster71.Census
end
end
/- AsterCutPair71 -/
section
/-! Integral evaluator for the three truncation terms. Every expression is a difference of naturals. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def coefPlus:ℕ→ℕ
 | 0=>54 | 1=>32 | 2=>118 | 3=>0 | 4=>86 | _=>64
theorem plus_eq(r:ℕ):(coefPlus r:ℤ)-54=coefD r:=by
 by_cases hr:r<5
 · interval_cases r<;>decide
 obtain⟨r,rfl⟩:∃i,r=i+5:=⟨r-5,by omega⟩
 rfl
def adjOne(x:ℕ):PairN:=
 (18*x*(x+2)^2*(x+4)+54*(x%2),0)
def adjTwo(x:ℕ):PairN:=
 (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)
def adjThree(x:ℕ):PairN:=
 (2*x^4+72*x+coefPlus (x%6),8*x^3+12*x^2+32*(x%3)*x+54)
theorem amt_one(x:ℕ):
  amt (adjOne x)=18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ):=by
 simp only[adjOne,amt];push_cast;ring
theorem amt_two(x:ℕ):
  amt (adjTwo x)=9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x):=by
 simp only[adjTwo,amt];push_cast;ring
theorem amt_three(x:ℕ):
  amt (adjThree x)=2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+coefD (x%6):=by
 simp only[adjThree,amt,←plus_eq];push_cast;ring
def adjust(f:ℕ→ PairN)(x y:ℕ):PairN:=
 if y≤x then f (x-y) else (0,0)
theorem adjust_eq{F:ℤ→ℤ}{f:ℕ→ PairN}(ht:∀x:ℕ,amt (f x)=F x)
  (hn:∀x:ℤ,x<0→F x=0)(x y:ℕ):
  amt (adjust f x y)=F ((x:ℤ)-y):=by
 unfold adjust
 split
 · rw[ht,Nat.cast_sub (by assumption)]
 rw[hn _ (by omega)]
 rfl
theorem adj_one:∀x:ℕ,amt (adjOne x)=firstCut x:=by
 intro x
 rw[amt_one,firstCut,ite_eq_left (by omega)]
 push_cast
 rfl
theorem adj_two:∀x:ℕ,amt (adjTwo x)=secondCut x:=by
 intro x
 rw[amt_two,secondCut,ite_eq_left (by omega)]
 push_cast
 rfl
theorem adj_three:∀x:ℕ,amt (adjThree x)=thirdCut x:=by
 intro x
 rw[amt_three,thirdCut,ite_eq_left (by omega)]
 push_cast
 rw[show((x:ℤ)%6).toNat=x%6 by omega]
end Aster71.Census
end
end
/- AsterRubric71 -/
section
/-! The full integer two-cap count as the sum of four signed contributions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def gradeA:ℕ→ℕ
 | 0=>864 | 1=>660 | 2=>672 | 3=>756 | 4=>768 | _=>564
def gradeB:ℕ→ℕ
 | 0=>360 | 1=>446 | 2=>424 | 3=>414 | 4=>392 | _=>478
def gradeC:ℕ→ℕ
 | 0=>864 | 1=>655 | 2=>608 | 3=>783 | 4=>736 | _=>527
def sourceN(a b:ℕ):PairN:=
 let r:=b%6
 (a*(24*b^3+252*b^2+792*b+gradeA r)+b*gradeB r+gradeC r,11*b^4+94*b^3+132*b^2)
def rubric(a b:ℕ):PairN:=
 plusN (plusN (sourceN a b) (adjust adjOne b (a+1)))
  (plusN (flipN (adjust adjTwo b (2*(a+1)))) (adjust adjThree b (3*(a+1))))
theorem amt_source(a b:ℕ):
  amt (sourceN a b) =
   a*(24*(b:ℤ)^3+252*b^2+792*b+gradeA (b%6))+b*gradeB (b%6)+gradeC (b%6)
   -(11*b^4+94*b^3+132*b^2):=by
 simp only[amt,sourceN]
 push_cast
 ring
theorem grade_eq(hr:r<6):
  (gradeA r:ℚ)=coefA r∧(gradeB r:ℚ)=coefB r∧(gradeC r:ℚ)=coefC r:=by
 interval_cases r<;>norm_num[gradeA,gradeB,gradeC,coefA,coefB,coefC]
theorem source_eq(a b:ℕ):
  (amt (sourceN a b):ℚ)=864*portion a b (b%6):=by
 obtain⟨ha,hb,hc⟩:=grade_eq (show b%6<6 by omega)
 rw[amt_source]
 unfold portion quartic
 push_cast
 rw[ha,hb,hc]
 ring
theorem amt_rubric(a b:ℕ):amt (rubric a b)=864*raw 1 3 a b:=by
 simp only[rubric,amt_plus,amt_flip,
  adjust_eq adj_one (fun x hx=>by rw[firstCut,ite_eq_right hx.not_ge]),
  adjust_eq adj_two (fun x hx=>by rw[secondCut,ite_eq_right hx.not_ge]),
  adjust_eq adj_three (fun x hx=>by rw[thirdCut,ite_eq_right hx.not_ge])]
 apply Int.cast_injective (α:=ℚ)
 push_cast
 rw[source_eq,raw_cut,extra]
 push_cast
 ring
end Aster71.Census
end
end
/- AsterFourth71 -/
section
/-! Fourth differences on affine sequences. Residues remain fixed along each lane. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem Fourth.transfer{f g:ℕ→ℤ}(h:Fourth n g)
  (he:∀i:ℕ,i<n→f i=g i):Fourth n f:=by
 intro i hi
 rw[he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
  he (i+4) (by omega),he (i+2) (by omega)]
 exact h i hi
theorem lane_mod{x:ℕ}{z t:ℤ}(hx:(x:ℤ)=z+m*t):
  x%m=(z%m).toNat:=by
 rw[←Int.toNat_natCast (x%m)]
 simp only[Int.natCast_emod,hx,Int.add_mul_emod_self_left]
def Regular(m:ℕ)(f:ℕ→ PairN):=
 ∀{n:ℕ} {x:ℕ→ℕ} (z t:ℤ),
  (∀i:ℕ,i<n→(x i:ℤ)=z+m*(i*t))→Fourth n (fun i=>amt (f (x i)))
theorem reg_one:Regular 2 adjOne:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  18*y*(y+2)^2*(y+4)+54*r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_one,lane_mod (m:=2) (hx i hi),hx i hi]
 rfl
theorem reg_two:Regular 2 adjTwo:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_two,lane_mod (m:=2) (hx i hi),hx i hi]
 rfl
theorem reg_three:Regular 6 adjThree:=by
 intro n x z t hx
 let r:=(z%6).toNat
 let s:=(z%3).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+6*(i*t)
  2*y^4-8*y^3-12*y^2+(72-32*s)*y+coefD r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 have he:(x i:ℤ)=z+(↑(3:ℕ):ℤ)*(2*(i*t)):=by rw[hx i hi];push_cast;ring
 rw[amt_three,lane_mod (m:=6) (hx i hi),lane_mod (m:=3) he,hx i hi]
 rfl
end Aster71.Census
end
end
/- AsterSourceSum71 -/
section
/-! Sum the main term, which is affine in the first cap and quartic in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem reg_source{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+(↑(6:ℕ):ℤ)*(i*t)):
  Fourth n (fun i=>amt (sourceN (x i) (y i))):=by
 let r:=(z%6).toNat
 apply Fourth.transfer (g:=fun i=>
  let w:ℤ:=z+6*(i*t)
  (a+i*b)*(24*w^3+252*w^2+792*w+gradeA r)+w*gradeB r+gradeC r
   -(11*w^4+94*w^3+132*w^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_source,lane_mod (m:=6) (hy i hi)]
 push_cast
 rw[hx i hi,hy i hi]
 rfl
theorem grouped_source{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+i*t):
  amt (grouped n 6 (fun i=>sourceN (x i) (y i))) =
   ∑i∈range n,amt (sourceN (x i) (y i)):=by
 apply amt_grouped Dp
 intro r _
 apply reg_source (a+r*b) (6*b) (z+r*t) t
 · intro i hi
   rw[hx _ ((lane_lt Dp).mp hi)];push_cast;ring
 intro i hi
 rw[hy _ ((lane_lt Dp).mp hi)];push_cast;ring
theorem Regular.group{f:ℕ→ PairN}{x:ℕ→ℕ}(h:Regular m f)(hm:0< m)
  (z t:ℤ)(hx:∀i:ℕ,i<n→(x i:ℤ)=z+i*t):
  amt (grouped n m (fun i=>f (x i)))= ∑i∈range n,amt (f (x i)):=by
 apply amt_grouped hm
 intro r _
 apply h (z+r*t) t
 intro i hi
 rw[hx _ ((lane_lt hm).mp hi)];push_cast;ring
end Aster71.Census
end
end
/- AsterWindowBounds71 -/
section
/-! Exact clipping of a progression to the nonnegative part of an affine function. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def enter(a b p q:ℕ):=
 if q<p then (b-a+(p-q)-1)/(p-q) else 0
def leave(a b p q n:ℕ):=
 if p<q then min n ((a+(q-p)-b)/(q-p))
  else if p=q∧a<b then 0 else n
theorem clip(a b p q i n:ℕ):
  enter a b p q≤ i∧i<leave a b p q n↔i<n∧b+i*q≤a+i*p:=by
 unfold enter leave
 rcases lt_trichotomy p q with h|rfl|h
 · rw[ite_eq_right h.not_gt,ite_eq_left h,lt_min_iff,Nat.lt_iff_add_one_le,
    Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<q-p by omega),
    Nat.add_mul,one_mul,Nat.mul_sub]
   have he:=Nat.mul_le_mul_left i h.le
   omega
 · split_ifs<;>omega
 rw[ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right (by omega),
  ←not_lt,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<p-q by omega),
  Nat.add_mul,one_mul,Nat.mul_sub]
 have he:=Nat.mul_le_mul_left i h.le
 omega
theorem sum_interval{M:Type} [AddCommMonoid M]{lo hi:ℕ}{g:ℕ→M}
  (hc:∀i:ℕ,lo≤ i→i<hi→i<n)
  (hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→ g i=0):
  ∑i∈range (hi-lo),g (lo+i)= ∑j∈range n,g j:=by
 let s:=(range n).filter (fun j=>lo≤j∧j<hi)
 have he: ∑i∈range (hi-lo),g (lo+i)= ∑j∈s,g j:=by
  refine sum_bij' (fun x _=>lo+x) (fun y _=>y-lo) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
  · intro x hx
    rw[mem_range] at hx
    exact mem_filter.mpr ⟨mem_range.mpr (hc _ (by omega) (by omega)),by omega⟩
  · intro y hy
    have:=(mem_filter.mp hy).2
    rw[mem_range];omega
  · intros;omega
  intro y hy
  have:=(mem_filter.mp hy).2
  omega
 rw[he]
 refine sum_subset (filter_subset _ _) fun i hi hn=>hz i (mem_range.mp hi) ?_
 exact fun h=>hn (mem_filter.mpr ⟨hi,h⟩)
end Aster71.Census
end
end
/- AsterClipSeries71 -/
section
/-! Evaluate one truncation term over a whole progression by restricting to its nonzero interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def clipped(f:ℕ→ PairN)(m a b p q n:ℕ):PairN:=
 let lo:=enter a b p q
 let hi:=leave a b p q n
 grouped (hi-lo) m (fun i=>f (a+(lo+i)*p-(b+(lo+i)*q)))
theorem amt_clipped{f:ℕ→ PairN}(hf:Regular m f)(hm:0< m)
  {x y:ℕ→ℕ}(hxy:∀i:ℕ,i<n→x i+(b+i*q)=y i+(a+i*p)):
  amt (clipped f m a b p q n)= ∑i∈range n,amt (adjust f (x i) (y i)):=by
 let lo:=enter a b p q
 let hi:=leave a b p q n
 have hc:∀i:ℕ,lo≤ i→i<hi→i<n∧b+i*q≤a+i*p:=
  fun i h₁ h₂=>(clip a b p q i n).mp ⟨h₁,h₂⟩
 have hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→amt (adjust f (x i) (y i))=0:=by
  intro i hn hi
  rw[clip] at hi
  have:=hxy i hn
  rw[adjust,ite_eq_right (by omega)]
  rfl
 rw[←sum_interval (hi:=hi) (lo:=lo) (fun i h₁ h₂=>(hc i h₁ h₂).1) hz]
 unfold clipped
 dsimp only
 rw[hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
 · refine sum_congr rfl fun i hi'=> ?_
   rw[mem_range] at hi'
   obtain⟨hn,he⟩:=hc (lo+i) (by omega) (by omega)
   have hh:=hxy (lo+i) hn
   rw[adjust,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by omega]
 intro i hi'
 obtain⟨_,he⟩:=hc (lo+i) (by omega) (by omega)
 rw[Nat.cast_sub he]
 push_cast
 ring
end Aster71.Census
end
end
/- AsterProgression71 -/
section
/-! Exact sum of the two-cap count along an affine progression of nonnegative caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def running(a w b u n:ℕ):PairN:=
 plusN (plusN (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u)))
  (clipped adjOne 2 w (a+1) b u n))
  (plusN (flipN (clipped adjTwo 2 w (2*(a+1)) (2*b) u n))
   (clipped adjThree 6 w (3*(a+1)) (3*b) u n))
theorem amt_running(ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w):
  amt (running a w b u n)= ∑i∈range n,amt (rubric (a-i*b) (w-i*u)):=by
 have hs:=grouped_source (x:=fun i=>a-i*b) (y:=fun i=>w-i*u) (n:=n)
  a (-(b:ℤ)) w (-(u:ℤ))
  (fun i hi=>by rw[Nat.cast_sub (ha i hi)];push_cast;ring)
  (fun i hi=>by rw[Nat.cast_sub (hw i hi)];push_cast;ring)
 have hx:∀i:ℕ,i<n→w-i*u+(a+1+i*u)=(a-i*b+1)+(w+i*b):=by
  intro i hi
  have:=ha i hi
  have:=hw i hi
  omega
 have h₁:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>a-i*b+1)
  (a:=w) (b:=a+1) (p:=b) (q:=u) reg_one Dp hx
 have hh (t:ℕ):∀i:ℕ,i<n→w-i*u+(t*(a+1)+i*u)=t*(a-i*b+1)+(w+i*(t*b)):=by
  intro i hi
  have he:=Nat.sub_add_cancel (hw i hi)
  have hf:=congrArg (fun v=>t*v) (Nat.sub_add_cancel (ha i hi))
  linarith only[he,hf]
 have h₂:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>2*(a-i*b+1))
  (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) reg_two Dp (hh 2)
 have h₃:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>3*(a-i*b+1))
  (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) reg_three Dp (hh 3)
 simp only[running,rubric,amt_plus,amt_flip,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]
end Aster71.Census
end
end
/- AsterTailCount71 -/
section
/-! Tail occupancy at a constant rate of decrease in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
def debitI(a w c d:ℕ):PairN:=
 if c≤a∧d≤w then rubric (a-c) (w-d) else (0,0)
theorem debitI_eq(a w c d:ℕ):amt (debitI a w c d)=864*debit a w c d:=by
 unfold debitI debit
 split
 · rw[amt_rubric,count_raw (standardS flat_standard) (standardT flat_standard) Dp]
 simp[amt]
def tailI(a w b u n:ℕ):=
 running (a-b) (w-u) b u (min n (min (a/b) (w/u)))
theorem tailI_eq(hb:0<b)(hu:0<u)(a w n:ℕ):
  amt (tailI a w b u n) =
   864*∑i∈range n,(debit a w ((i+1)*b) ((i+1)*u):ℤ):=by
 let m:=min n (min (a/b) (w/u))
 have hc (i:ℕ):i< m↔i<n∧(i+1)*b≤a∧(i+1)*u≤w:=by
  unfold m
  rw[lt_min_iff,lt_min_iff,←Nat.le_div_iff_mul_le hb,←Nat.le_div_iff_mul_le hu]
  rfl
 have ha (i:ℕ) (hi:i<m):i*b≤a-b:=by
  have:=((hc i).mp hi).2.1
  rw[Nat.add_mul,one_mul] at this
  omega
 have hw (i:ℕ) (hi:i<m):i*u≤w-u:=by
  have:=((hc i).mp hi).2.2
  rw[Nat.add_mul,one_mul] at this
  omega
 change amt (running (a-b) (w-u) b u m)=_
 rw[amt_running ha hw,mul_sum]
 refine Eq.trans ?_ (sum_subset (range_mono (show m≤n from min_le_left ..)) ?_)
 · refine sum_congr rfl fun i hi=> ?_
   obtain⟨_,hg⟩:=(hc i).mp (mem_range.mp hi)
   rw[←debitI_eq,debitI,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
   rw[show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by omega]
 intro i hi hn
 rw[mem_range] at hi hn
 rw[hc] at hn
 rw[debit,ite_eq_right (by tauto)]
 simp
end Aster71.Tests
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterFloorCount71 -/
section
/-! Exact occupancy with a prescribed number of initial rows at the unshifted rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
/-- Evaluate a long prefix in residue classes, by the same quartic
formula as for the tail. Keep direct addition on short prefixes. -/
def headI(a w b u z:ℕ):PairN:=
 if z≤24 then totalN (fun i=>debitI a w ((i+1)*b) ((i+1)*u)) z
 else tailI a w b u z
theorem headI_eq(hb:0<b)(hu:0<u)(a w z:ℕ):
  amt (headI a w b u z) =
  ∑i∈range z,amt (debitI a w ((i+1)*b) ((i+1)*u)):=by
 unfold headI
 split
 · exact amt_total _ _
 rw[tailI_eq hb hu,mul_sum]
 exact sum_congr rfl (fun _ _=>(debitI_eq ..).symm)
def floorN(a w b u r t z:ℕ):PairN:=
 plusN (headI a w b u z)
  (tailI (a-z*b) (w-z*u) (b+r) (u+t) (a-z))
def occI(a w b u r t z:ℕ):=
 let x:=floorN a w b u r t z
 (x.1-x.2)/864
theorem roomAt_tail(ha:z*b≤a)(hw:z*u≤w)(r t i:ℕ):
  roomAt a w b u r t z (z+i+1) =
   debit (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)):=by
 rw[roomAt,show z+i+1-z=i+1 by omega,
  show(i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
  show(i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
 unfold debit
 simp only[show z*b+(i+1)*(b+r)≤a↔(i+1)*(b+r)≤a-z*b by omega,
  show z*u+(i+1)*(u+t)≤w↔(i+1)*(u+t)≤w-z*u by omega,
  Nat.sub_add_eq]
theorem floorN_eq(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  amt (floorN a w b u r t z)=864*occupancy a w b u r t z a:=by
 have hz:=(Nat.le_mul_of_pos_right z hb).trans ha
 have he:∀f:ℕ→ℕ,∑i∈range a,f i=(∑i∈range z,f i)+
   ∑j∈range (a-z),f (z+j):=fun f=>by
  rw[←sum_range_add,Nat.add_sub_of_le hz]
 rw[floorN,amt_plus,headI_eq hb hu,tailI_eq (by omega) (by omega),occupancy,he]
 simp only[Nat.cast_add,Nat.cast_sum,mul_add,roomAt_tail ha hw]
 congr 1
 rw[mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[debitI_eq,roomAt,Nat.sub_eq_zero_of_le (show i+1≤z from hi)]
 simp
theorem occI_eq(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  occI a w b u r t z= occupancy a w b u r t z a:=by
 have he:=floorN_eq hb hu ha hw r t
 unfold amt at he
 unfold occI
 dsimp only
 omega
end Aster71.Tests
end
end
/- AsterPowerCount71 -/
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{k:ℕ}
/-- Sum a positive part by telescoping two natural polynomials. The last
argument of each polynomial stays nonnegative, including the zero term. -/
private theorem sum_endpoints(P Q:ℕ→ℕ)(d:ℕ)(hd:0<d)(hk:0<k)
  (z n m:ℕ)(hm:0< m)
  (step:∀x,P (x+k)+Q x=Q (x+k)+P x+d*x^m):
  (P (z+k)+Q (z+k-min n (z/k+1)*k) -
    (Q (z+k)+P (z+k-min n (z/k+1)*k)))/d =
   ∑i∈range n,(z-i*k)^m:=by
 have total (l:ℕ) (hl:l≤z/k+1):
   P (z+k)+Q (z+k-l*k) =
    Q (z+k)+P (z+k-l*k)+d*(∑i∈range l,(z-i*k)^m):=by
  induction l with
  | zero=>simp[add_comm]
  | succ l ih=>
   have he:=ih (by omega)
   have hz:l*k≤z:=(Nat.le_div_iff_mul_le hk).mp (by omega)
   have hb:=step (z-l*k)
   rw[show z+k-l*k=z-l*k+k by omega] at he
   rw[show z+k-(l+1)*k=z-l*k by rw[Nat.add_mul,one_mul];omega,
     sum_range_succ,Nat.mul_add]
   omega
 have hh:=total (min n (z/k+1)) (min_le_right ..)
 rw[hh,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
 refine sum_subset (range_mono (min_le_left ..)) fun i hi hn=> ?_
 rw[mem_range] at hi hn
 have hx:z< i*k:=by
  rw[←not_le, ←Nat.le_div_iff_mul_le hk]
  omega
 rw[Nat.sub_eq_zero_of_le hx.le,zero_pow hm.ne']
def fourthPos(k x:ℕ):=6*x^5+10*k^2*x^3
def fourthNeg(k x:ℕ):=15*k*x^4+k^4*x
def thirdPos(k x:ℕ):=x^4+k^2*x^2
def thirdNeg(k x:ℕ):=2*k*x^3
def powerI(z k n m:ℕ):=
 let x:=z+k
 let y:=x-(n-(n-(z/k+1)))*k
 if m=4∧0<k then
  (fourthPos k x+fourthNeg k y-(fourthNeg k x+fourthPos k y))/(30*k)
 else if m=3∧0<k then
  (thirdPos k x+thirdNeg k y-(thirdNeg k x+thirdPos k y))/(4*k)
 else
  let g:=series (min n (z/k+1)) (fun i=>((z-i*k)^m,0))
  g.1-g.2
theorem powerI_eq(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  powerI z k n m= ∑i∈range n,(z-i*k)^m:=by
 dsimp only[powerI]
 have low (i j:ℕ):i-(i-j)=min i j:=by omega
 rw[low]
 rcases hm with rfl|rfl
 · rw[ite_eq_right (by omega),ite_eq_left (And.intro rfl hk)]
   apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
   intro x
   unfold thirdPos thirdNeg
   ring
 rw[ite_eq_left (And.intro rfl hk)]
 apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
 intro x
 unfold fourthPos fourthNeg
 ring
theorem powerI_score(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  (powerI z k n m:ℚ)=powers z k n m:=by
 rw[powerI_eq hk hm,powers,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow]
 by_cases h:i*k≤z
 · rw[Nat.cast_sub h,Nat.cast_mul,max_eq_right]
   exact sub_nonneg.mpr (by exact_mod_cast h)
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
 exact sub_nonpos.mpr (by exact_mod_cast (show z≤ i*k by omega))
end Aster71.Tests
end
end
/- AsterPowerScale71 -/
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f q k:ℕ}
theorem cast_pospart(a b:ℕ):
  ((a-b:ℕ):ℚ)=max 0 ((a:ℚ)-b):=by
 by_cases he:b≤a
 · rw[Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
  max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega)))]
theorem powerI_scale(hk:0<k)(hf:0<f)(z q n:ℕ):
  (powerI (z*f-q) (k*f) n 4:ℚ) =
   powers (z-(q:ℚ)/f) k n 4*(f:ℚ)^4:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[powerI_eq (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow,←Nat.sub_add_eq,cast_pospart,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
  zero_mul]
 push_cast
 rw[sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
 congr 2
 ring
def normI(h:ℕ):=24*720*h^2
theorem gross_score(hk:0<k)(h z n:ℕ):
  gross h z k n=(powerI z k n 4:ℚ)/normI h:=by
 rw[gross,←powerI_score hk (Or.inr rfl),normI]
 norm_num
theorem gross_shift(hk:0<k)(hf:0<f)(h z q n:ℕ):
  gross h (z-(q:ℚ)/(2*f)) k n =
   (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4):=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[gross,powerI_scale hk (show 0<2*f by omega),normI]
 push_cast
 rw[mul_div_mul_right _ _ (by positivity:(2*(f:ℚ))^4≠0)]
 norm_num
end Aster71.Tests
end
end
/- AsterCostBand71 -/
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f q k h:ℕ}
def Step(n:ℕ)(x:ℚ):=(n:ℚ)≤x∧x≤(n:ℚ)+1
theorem band_div(a:ℕ)(hb:0<b):Step (a/b) ((a:ℚ)/b):=by
 have hb':(0:ℚ)<b:=by exact_mod_cast hb
 constructor
 · rw[le_div_iff₀ hb']
   exact_mod_cast Nat.div_mul_le_self a b
 rw[div_le_iff₀ hb']
 have h₁:a<(a/b+1)*b:=by
  by_contra! hn
  have:=(Nat.le_div_iff_mul_le hb).mpr hn
  omega
 exact_mod_cast h₁.le
def grossI(h z k n:ℕ):=powerI z k n 4/normI h
def rawI(h z k f q n:ℕ):=
 powerI z k n 4*f/(normI h*q)
def centerI(h z k f q n:ℕ):=
 powerI (z*(2*f)-q) (k*(2*f)) n 4*f/(normI h*(2*f)^4*q)
theorem normI_pos(hh:0<h):0<normI h:=by unfold normI;positivity
theorem grossI_ok(hh:0<h)(hk:0<k)(z n:ℕ):
  Step (grossI h z k n) (gross h z k n):=by
 rw[grossI,gross_score hk]
 exact band_div _ (normI_pos hh)
theorem rawI_ok(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)):=by
 rw[rawI,gross_score hk]
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
 simpa only[Nat.cast_mul] using he
theorem centerI_ok(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n):=by
 rw[centerI,basic,div_div,show(q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
  gross_shift hk hf]
 have hx:=normI_pos hh
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=band_div (powerI (z*(2*f)-q) (k*(2*f)) n 4*f)
  (show 0<normI h*(2*f)^4*q by positivity)
 simpa only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he
end Aster71.Tests
end
end
/- AsterPay71 -/
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h:ℕ}{x:ℚ}
def premI(h z k n:ℕ):=
 (z*powerI z k n 3-powerI z k n 4)/(6*720*k*h^2)+1
theorem premI_ok(hh:0<h)(hk:0<k)(z n:ℕ):
  premium h z k n≤premI h z k n:=by
 have he:=(band_div (z*powerI z k n 3-powerI z k n 4)
  (show 0<6*720*k*h^2 by positivity)).2
 rw[premI,Nat.cast_add,Nat.cast_one]
 refine le_trans ?_ he
 rw[premium,←powerI_score hk (Or.inl rfl),←powerI_score hk (Or.inr rfl),
  cast_pospart,Nat.cast_mul]
 simp only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)
def budget:=891814603353275572262
theorem budget_lt:(budget:ℚ)<longSum:=by norm_num[budget,longSum]
def pay(A a κ d f:ℕ):=(budget-A-a-2)*d/(κ*f)
theorem pay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤budget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f)<longSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:pay A a κ d f*(κ*f)≤(budget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(pay A a κ d f:ℚ)*(κ*f)≤((budget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*pay A a κ d f/((d:ℚ)/f)≤((budget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ)=(budget:ℚ):=by
  exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
 linarith only[ha',hx.2,ht',budget_lt]
end Aster71.Tests
end
end
/- AsterCenterCheck71 -/
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h p q:ℕ}{x y:ℚ}
def premiumOK(b p t q d:ℕ):=
 p≤t∨p^2*q≤4*b*t*d
instance:Decidable (premiumOK b p t q d):=by unfold premiumOK;infer_instance
theorem premiumOK.sound(ht:premiumOK b p t q d)(hf:0<f)
  (hp:x≤p)(hx:0≤x)(hb:Step b y):
  x≤t∨x^2*((q:ℚ)/f)≤4*y*t*((d:ℚ)/f):=by
 rcases ht with ht|ht
 · left;exact hp.trans (by exact_mod_cast ht)
 right
 rw[←mul_div_assoc,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have ht':(p:ℚ)^2*q≤4*(b:ℚ)*t*d:=by exact_mod_cast ht
 exact(mul_le_mul_of_nonneg_right (sq_le_sq₀ hx (hx.trans hp) |>.mpr hp)
  (Nat.cast_nonneg q)).trans (ht'.trans
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb.1 (by norm_num)) (Nat.cast_nonneg t)) (Nat.cast_nonneg d)))
def centeredI(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤budget∧premiumOK b (premI h z g n) (pay A b κ d f) q d
instance:Decidable (centeredI A h k c z d f κ n):=by
 unfold centeredI;dsimp only;infer_instance
theorem add_ratio(hf:0<f)(c d:ℕ):
  (((c*f+d:ℕ):ℚ)/f)=c+(d:ℚ)/f:=by
 push_cast
 rw[add_div,mul_div_cancel_right₀ _ (by positivity)]
theorem centeredI.sound(hg:centeredI A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ longSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (pay_ok hd hf ha hb κ)
end Aster71.Tests
end
end
/- AsterSplitTest71 -/
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h p q e:ℕ}{x y:ℚ}
theorem surcharge(hx:Step u x)(hy:Step v y)
  (he:d*(u+1)≤d*(e*v)+p):
  d*(x-e*y)≤(p:ℚ):=by
 have he':(d:ℚ)*(u+1)≤d*(e*v)+p:=by exact_mod_cast he
 have h₁:=mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
 have h₂:=mul_le_mul_of_nonneg_left hy.1 (show 0≤(d:ℚ)*e by positivity)
 linarith only[he',h₁,h₂]
def insideI(a h k c z d f n t e:ℕ):=
 d*(a+1)≤d*(e*rawI h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f
def outsideI(h k c z d f n t e:ℕ):=
 d*(grossI h z (k+c) n+1) ≤
  d*grossI h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)
instance:Decidable (insideI a h k c z d f n t e):=by unfold insideI;infer_instance
instance:Decidable (outsideI h k c z d f n t e):=by unfold outsideI;infer_instance
theorem insideI.sound(hg:insideI (rawI h z (k+c) f (c*f+d) n) h k c z d f n t e)
  (hh:0<h)(hk:0<k)(hd:0<d)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(gross h z (k+c) n/(c+(d:ℚ)/f)-e*gross h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
   (t:ℚ)*c*e*((e:ℚ)-1):=by
 have hi:=surcharge (rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
  (rawI_ok hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
  (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
 rw[add_ratio hf,add_ratio hf] at hi
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 simpa only[←mul_div_assoc] using hi
theorem outsideI.sound(hg:outsideI h k c z d f n t e)(hh:0<h)
  (hk:0<k)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(gross h z (k+c) n-gross h z (k+e*c) n) ≤
   (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1):=by
 have hg':=hg
 unfold outsideI at hg'
 have hi:=surcharge (grossI_ok hh (show 0<k+c by omega) z n)
  (grossI_ok hh (show 0<k+e*c by omega) z n)
  (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[one_mul] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 refine hi.trans_eq ?_
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 field_simp
end Aster71.Tests
end
end
/- AsterValidCheck71 -/
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h:ℕ}
def splitI(A h k c z d f κ n m l:ℕ):=
 let b:=rawI h z (k+c) f (c*f+d) n
 let t:=pay A b κ d f
 0<c∧2≤ m∧A+b+2≤budget ∧
  check (fun i=>decide (insideI b h k c z d f n t (i+2))) (m-2)=true ∧
  (m≤l→ outsideI h k c z d f n t m)
instance:Decidable (splitI A h k c z d f κ n m l):=by unfold splitI;dsimp only;infer_instance
theorem splitI.sound(hg:splitI A h k c z d f κ n m l)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f):
  Valid h k c z ((d:ℚ)/f) n l A κ longSum:=by
 obtain⟨hc,hm,ha,hi,ho⟩:=hg
 have hb:=rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[add_ratio hf,Nat.cast_add] at hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 refine(split_bound (by positivity:(0:ℚ)<c) hr (by positivity:(0:ℚ)<h) hm
  (Nat.cast_nonneg (pay A (rawI h z (k+c) f (c*f+d) n) κ d f))
  ?_ ?_).valid hr (pay_ok hd hf ha hb κ)
 · intro e he he'
   obtain⟨i,rfl⟩:∃i,e=i+2:=⟨e-2,by omega⟩
   exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
 exact fun hm'=>(ho hm').sound hh hk hf hm
def validI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then centeredI A h k c z d f κ n else splitI A h k c z d f κ n (j-2) l)
instance:Decidable (validI A h k c z d f κ n l j):=by unfold validI;infer_instance
theorem validI.sound(hg:validI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ longSum:=by
 obtain⟨hh,hk,hd,hf,he⟩:=hg
 split at he
 · exact centeredI.sound he hh hk hd hf l
 exact splitI.sound he hh hk hd hf
end Aster71.Tests
end
end
/- AsterErrorBound71 -/
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f κ p q ε:ℕ}
theorem density_eq(n f:ℕ):density f n=(↑(720*n:ℕ):ℚ)/f:=by
 rw[density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]
theorem marginI(hf:0<f)(hq:0<q)
  (hh:117673*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f)):
  117673*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have he:117673*(y:ℚ)*p*(2*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*2*f):=by exact_mod_cast hh
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
theorem horizontalI(hq:0<q)(hh:144503*20*q≤p*s):
  ((144500+3:ℕ):ℚ)*20≤(p:ℚ)/q*s:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
theorem verticalI(hq:0<q)(hh:63003*q≤p*v):
  ((63000+3:ℕ):ℚ)≤(p:ℚ)/q*v:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
end Aster71.Tests
end
end
/- AsterGateCheck71 -/
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f κ p q ε:ℕ}
variable{L₀:ℕ}
def gateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*vRate u ∧
  117673*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f) ∧
  validI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (gateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold gateI;dsimp only;infer_instance
theorem gateI.sound(hg:gateI b u r t z n m L₀ s f κ ε p q j):
  Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact marginI hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum:=validI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end Aster71.Tests
end
end
/- AsterWindowTest71 -/
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
structure Window where
 lo:ℕ
 hi:ℕ
 left:ℕ
 right:ℕ
 eps:ℕ
 first:ℕ
 last:ℕ
variable{D:Window}{f:ℕ}
def windowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  gateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  gateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (windowI D u r t z n f):=by
 unfold windowI;dsimp only;infer_instance
theorem windowI.sound(h:windowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  Licensed 144500 63000 b u r t z n f longSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
/-- If the initial segment already exhausts a box, later
shifts have no effect on its occupancy. -/
theorem occupancy_unshifted{a w b u z:ℕ}
  (h:¬ (z*b≤a∧z*u≤w))(r t n:ℕ):
  occupancy a w b u r t z n= occupancy a w b u 0 0 0 n:=by
 refine sum_congr rfl fun i _=> ?_
 by_cases h₁:i+1≤z
 · simp[roomAt,Nat.sub_eq_zero_of_le h₁]
 have hb:=Nat.mul_le_mul_right b (le_of_not_ge h₁)
 have hu:=Nat.mul_le_mul_right u (le_of_not_ge h₁)
 have hp:¬ ((i+1-z)*r+(i+1)*b≤a∧(i+1-z)*t+(i+1)*u≤w):=by omega
 have hq:¬ ((i+1)*b≤a∧(i+1)*u≤w):=by omega
 unfold roomAt debit
 rw[if_neg hp]
 simp only[Nat.mul_zero,Nat.zero_add,if_neg hq]
private theorem ni7c(l:ℕ)(hi:l*46272<15645492044011918439):l*46272<15645492044011918439:=hi
def light(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then occI 7619 3284 l u r t z
   else occI 7619 3284 l u 0 0 0)*46272<15645492044011918439
instance:Decidable (light l u r t z):=by unfold light;infer_instance
theorem light.sound(h:light l u r t z)(hl:l≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)<shortSum:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=ni7c _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←occI_eq hb hu ha.1 ha.2,shortSum,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),shortSum,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
theorem fee_mono(h:b≤v)(u:ℕ):fee b u b u≤fee v u v u:=by
 unfold fee mv originRate
 dsimp only
 gcongr
end Aster71.Tests
end
end
/- AsterWindowRows71 -/
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{D:Window}{foreign:Bool}{L:List Window}
def prize(W:Trial)(foreign:Bool)(u:ℕ):=W.price (if foreign then 2*u else u)
def testI(W:Trial)(foreign:Bool)(u:ℕ)(D:Window):=
 let n:=prize W foreign u
 if foreign=true∧D.first=0 then Below D.hi u D.hi u n
 else if foreign=false∧(D.hi≤229∨229<D.lo)∧light D.lo u W.r W.t W.z then
  windowI D u W.r W.t W.z n (if D.hi≤229 then tierFee u else 7717500000)
 else windowI D u W.r W.t W.z n (117673^2)
instance:Decidable (testI W foreign u D):=by unfold testI;dsimp only;infer_instance
def allowed(W:Trial)(foreign:Bool)(u b:ℕ):=
 let n:=prize W foreign u
 if foreign then discard b u<n∨Plain b u W.r W.t W.z n
 else Afford b u W.r W.t W.z n
theorem testI.sound(h:testI W foreign u D)
  (hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):allowed W foreign u b:=by
 unfold testI at h
 dsimp only at h
 split at h
 · rename_i hh
   rw[allowed,hh.1]
   left
   exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (by simpa[hh.1] using
    (show fee D.hi u D.hi u<720*prize W foreign u from h)))
 split at h
 · rename_i hh
   rw[hh.1] at h ⊢
   have eq:(b≤229)=(D.hi≤229):=propext (by have:=hh.2.1;omega)
   refine Or.inr ⟨hh.2.2.sound hl,?_⟩
   simp only[eq]
   simpa only[apply_ite (Nat.cast:ℕ→ℚ),Nat.cast_ofNat] using h.sound hu hl hv
 have he:Plain b u W.r W.t W.z (prize W foreign u):=by
  simpa only[Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
 cases foreign
 · exact Or.inl he
 exact Or.inr he
def coverI(W:Trial)(foreign:Bool)(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧testI W foreign u D) && coverI W foreign u v (D.hi+1) L
theorem covered(h:coverI W foreign u v l L=true)
  (hu:3≤u)(hl:l≤b)(hv:b≤v):allowed W foreign u b:=by
 induction L generalizing l with
 | nil=>
  have:=of_decide_eq_true (show decide (v<l)=true from h)
  omega
 | cons D L ih=>
  rw[coverI,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases le_or_gt b D.hi with he|he
  · exact h.1.2.sound hu (h.1.1.trans hl) he
  exact ih h.2 he
end Aster71.Tests
end
end
/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{foreign:Bool}{L M:List (List Window)}
def weightI(foreign:Bool)(u:ℕ):=if foreign then 2*u else u
def upperI(W:Trial)(foreign:Bool):=if foreign then (251-W.r)/2 else 251-W.r
def lowerI(W:Trial)(foreign:Bool)(u:ℕ):=
 if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)
def scanI(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (109<weightI foreign i+W.t)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanI W foreign (i+1) M
def scanChunk(W:Trial)(foreign:Bool)(stop:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (i=stop)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanChunk W foreign stop (i+1) M
theorem scanJoin{j:ℕ}
  (h:scanChunk W foreign j i L=true)(g:scanI W foreign j M=true):
  scanI W foreign i (L++M)=true:=by
 induction L generalizing i with
 | nil=>
  rw[scanChunk,decide_eq_true_eq] at h
  rwa[List.nil_append,h]
 | cons x xs ih=>
  rw[scanChunk,Bool.and_eq_true] at h
  rw[List.cons_append,scanI,Bool.and_eq_true]
  exact⟨h.1,ih h.2⟩
theorem scan_ok(h:scanI W foreign i L=true)
  (hi:i≤u)(hu:3≤u)(hw:weightI foreign u+W.t≤109)
  (hl:lowerI W foreign u≤b)(hv:b≤upperI W foreign):
  allowed W foreign u b:=by
 induction L generalizing i with
 | nil=>
  rw[scanI,decide_eq_true_eq] at h
  unfold weightI at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[scanI,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def scans(W:Trial)(L M:List (List Window)):=
 decide (0<W.c) && scanI W false 3 L && scanI W true 3 M
end Aster71.Tests
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section Arc033
set_option autoImplicit false
/- AsterSurpluses71 -/
section
/-! Truncated columns and both scalar interpolation surpluses. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem trunc_columns(hd:0<d)(a w n:ℕ):
  Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n:=by
 unfold Contact.columns
 symm
 refine sum_subset ?_ ?_
 · intro x hx
   obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
   exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
 intro x hx he
 obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
 apply Nat.sub_eq_zero_of_le
 by_contra! h
 apply he
 exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
  rw[mul_comm];exact h.le)),h₂⟩
def columnsFast(a w d n:ℕ):=
 let k:=min a (n/d)
 n*massFast k w-d*degFast k w
theorem columns_fast(hd:0<d)(ha:w≤a)(hw:d*w≤n):
  Contact.columns a w w d n=columnsFast a w d n:=by
 have hh:=(Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw[mul_comm];exact hw)
 rw[trunc_columns hd,linear_fast (le_min ha hh)
  (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
   (Nat.mul_div_le n d))]
 rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sources:Contact.TwoSurpluses:=
 ⟨@Aster71.Bevel.Tilt.Mix.towerSmall,@Aster71.Bevel.Tilt.Mix.towerLarge⟩
end Aster71.Biv
end
end
end Arc033
section Arc034
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
-- A run of singleton windows with a common upper endpoint. The lower
-- endpoint and both abscissae depend only on the row and the endpoint.
-- Each 50-bit record holds eps, first and last in 39, 6 and 5 bits.
def arcRows(h:ℕ):ℕ→ℕ→ℕ→ List (List Window)
 | 0,_,_=>[]
 | n+1,i,v=>
  [⟨(i+5)/3,h,66*i+33,40*(h-1),v%549755813888,
   (v/549755813888)%64,(v/35184372088832)%32⟩] ::
  arcRows h n (i+1) (v/1125899906842624)
def arcBlanks(h:ℕ)(xs:List (List Window)):ℕ→ℕ→ List (List Window)
 | 0,_=>xs
 | n+1,i=>[⟨(i+5)/3,h,0,0,0,0,0⟩] :: arcBlanks h xs n (i+1)
def focusOnly:Trial:=⟨2000,0,0,0,List.replicate 107 251⟩
namespace PassfocusOnly
theorem projection_ok:checkProjection focusOnly=true:=by decide+kernel
def home:List (List Window):=List.replicate 107 []
def far:List (List Window):=[
 [⟨1,125,0,0,0,0,0⟩],
 [⟨2,125,0,0,0,0,0⟩],
 [⟨2,125,0,0,0,0,0⟩],
 [⟨2,125,0,0,0,0,0⟩],
 [⟨3,125,0,0,0,0,0⟩],
 [⟨3,125,0,0,0,0,0⟩],
 [⟨3,125,0,0,0,0,0⟩],
 [⟨4,125,0,0,0,0,0⟩],
 [⟨4,125,0,0,0,0,0⟩],
 [⟨4,125,0,0,0,0,0⟩],
 [⟨5,125,0,0,0,0,0⟩],
 [⟨5,125,0,0,0,0,0⟩],
 [⟨5,125,0,0,0,0,0⟩],
 [⟨6,125,0,0,0,0,0⟩],
 [⟨6,125,0,0,0,0,0⟩],
 [⟨6,125,0,0,0,0,0⟩],
 [⟨7,125,0,0,0,0,0⟩],
 [⟨7,125,0,0,0,0,0⟩],
 [⟨7,125,0,0,0,0,0⟩],
 [⟨8,125,0,0,0,0,0⟩],
 [⟨8,125,0,0,0,0,0⟩],
 [⟨8,125,0,0,0,0,0⟩],
 [⟨9,125,0,0,0,0,0⟩],
 [⟨9,125,0,0,0,0,0⟩],
 [⟨9,125,0,0,0,0,0⟩],
 [⟨10,125,0,0,0,0,0⟩],
 [⟨10,125,0,0,0,0,0⟩],
 [⟨10,125,4960,4960,40463990419,1,1⟩],
 [⟨11,125,4960,4960,41595709188,1,1⟩],
 [⟨11,125,4960,4960,42729598715,1,1⟩],
 [⟨11,125,4960,4960,43865786359,1,1⟩],
 [⟨12,125,4960,4960,45004386283,1,1⟩],
 [⟨12,125,4960,4960,46145501011,1,1⟩],
 [⟨12,125,4960,4960,47289222785,1,1⟩],
 [⟨13,125,4960,4960,48435634719,1,1⟩],
 [⟨13,125,4960,4960,49584811815,1,1⟩],
 [⟨13,125,4960,4960,50736821835,1,1⟩],
 [⟨14,125,4960,4960,51891726066,1,1⟩],
 [⟨14,125,4960,4960,53049579991,1,1⟩],
 [⟨14,125,4960,4960,54210733879,1,1⟩],
 [⟨15,125,4960,4960,55374333300,1,1⟩],
 [⟨15,125,4960,4960,56541319585,1,1⟩],
 [⟨15,125,4960,4960,57711430231,1,1⟩],
 [⟨16,125,4960,4960,58884699261,1,1⟩],
 [⟨16,125,4960,4960,60061157545,1,1⟩],
 [⟨16,125,4960,4960,61240833086,1,1⟩],
 [⟨17,125,4960,4960,62423751275,1,1⟩],
 [⟨17,125,4960,4960,63609935123,1,1⟩],
 [⟨17,125,4960,4960,64799405461,1,1⟩],
 [⟨18,125,4960,4960,65992181132,1,1⟩],
 [⟨18,125,4960,4960,67188279155,1,1⟩],
 [⟨18,125,4960,4960,68387714874,1,1⟩]]
theorem coverage:scans focusOnly home far=true:=by decide+kernel
theorem valid:focusOnly.Checked:=by
 have h:=coverage
 let W:=focusOnly
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassfocusOnly
def broad:Trial:=⟨2360,0,0,0,[45,42,40,38,36,33,30,35,31,26]⟩
end Aster71.Tests
end
end Arc034
/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
namespace Trial
variable{W:Trial}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
structure Scoped(W:Trial) (v:ℕ):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤109→u≤v →
  2*u-1<2*(W.width-1) ∧
  projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u
 localPrice:∀b u,W.Conditions b u→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)
 foreign:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109→2*u≤v →
  discard b u<W.price (2*u)∨Plain b u W.r W.t W.z (W.price (2*u))
namespace Scoped
variable{V:ℕ}
theorem positive(h:Scoped W V)(hu:0<u):0<W.price u:=by
 have:=h.rate
 unfold price
 positivity
theorem full(h:Scoped W V)(g:Concrete k f y)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card)(hv:u≤V):
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 obtain⟨h₁,h₂⟩:=h.project u hu hw hv
 exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
  (show b≤W.width by unfold width;omega) (Nat.sub_le ..) h₁))
theorem descent(h:W.Scoped V)(g:Setup f y)(hh:Full f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card)(hv:u≤V):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=first_factor (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=paired hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.price_mono hu').trans hx
 rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=setup_lift L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,eval_base]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.Scoped V)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hx:W.price u≤T.card)(hv:u≤V):
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hf:=h.full g hF hm hh hu hb hw hx hv
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.descent (L:=L) g.toSetup hf hp hd hb hw hx hv
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
  (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))
end Scoped
end Trial
end Aster71.Layers
end
end
section TrimTrial
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{b u v i j a r t:ℕ}{W:Trial}
def limitA(W:Trial)(a:ℕ):=if a=0 then 251-W.r else a
def limitU(W:Trial)(v:ℕ):=if v=0 then 109-W.t else v
def flood(W:Trial):Trial:=⟨W.c,W.r,W.t,W.z,List.replicate 107 251⟩
def smallProjection(W:Trial)(v:ℕ):=
 check (fun i=>
  let u:=i+1
  let s:=2*(W.width-1)
  let v:=2*u-1
  decide (v<s∧projectedI W.width u s v (W.price u))) (limitU W v)
theorem small_sound(h:smallProjection W v=true)
  (hu:0<u)(hv:u≤limitU W v):
  2*u-1<2*(W.width-1) ∧
  projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<limitU W v by omega)
 dsimp only at hh
 exact⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩
structure Trimmed(W:Trial) (a v:ℕ):Prop where
 globalCheck:(flood W).Scoped (limitU W v)
 charge:∀b u,3≤u→u≤3*b→ b≤limitA W a→u≤limitU W v→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)
theorem Trimmed.checked(h:Trimmed W 0 0):W.Checked:=by
 refine⟨h.globalCheck.rate,fun u hu hv=>h.globalCheck.project u hu hv (by simp[limitU];omega),?_,fun b u hu he hb ht=>h.globalCheck.foreign b u hu he hb ht (by simp[limitU];omega)⟩
 rintro b u ⟨hu,hb,hr,ht⟩ hl
 exact h.charge b u hu hb (by simp[limitA];omega) (by simp[limitU];omega) hl
def scanHere(W:Trial)(a v:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v< i)
 | i,L::M=>coverI W false i (limitA W a) (lowerI W false i) L &&
  scanHere W a v (i+1) M
theorem scanHere.sound{M:List (List Window)}(h:scanHere W a v i M=true)
  (hi:i≤u)(hu:3≤u)(hb:u≤3*b)(ha:b≤limitA W a)(hv:u≤limitU W v)
  (hl:W.limit u<b):Afford b u W.r W.t W.z (W.price u):=by
 induction M generalizing i with
 | nil=>
  rw[scanHere,decide_eq_true_eq] at h
  omega
 | cons M N ih=>
  rw[scanHere,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu (by simp[lowerI];omega) ha
  exact ih h.2 he
def scanCap(v:ℕ)(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v<weightI foreign i)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanCap v W foreign (i+1) M
theorem scanCap_ok{foreign:Bool}{L:List (List Window)}(h:scanCap v W foreign i L=true)
  (hi:i≤u)(hu:3≤u)(hw:weightI foreign u≤limitU W v)
  (hl:lowerI W foreign u≤b)(hv:b≤upperI W foreign):
  allowed W foreign u b:=by
 induction L generalizing i with
 | nil=>
  rw[scanCap,decide_eq_true_eq] at h
  unfold weightI at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[scanCap,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def trimTest(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && smallProjection W v && scanHere W a v 3 M && scanCap v W true 3 N
theorem trimTest.sound{M N:List (List Window)}(h:trimTest W a v M N=true):
  Trimmed W a v:=by
 simp only[trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hc,hp⟩,hs⟩,hf⟩:=h
 refine⟨⟨hc,fun _ hu _ hv=>small_sound hp hu hv,?_,?_⟩,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   change b+W.r≤251 at hb
   change u+W.t≤109 at ht
   have hh:u-3<107:=by omega
   simp only[Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
   omega
 · intro b u hu he hb ht hv
   exact scanCap_ok hf hu hu hv (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];change 2*b+W.r≤251 at hb;omega)
 exact fun _ _ hu=>scanHere.sound hs hu hu
end Aster71.Tests
end
end TrimTrial
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open Tests
def priority(b u:ℕ):=211*u+b
def ShortPick(f:Family)(y:K→ Coord→E)(R H:MvPolynomial Coord (Polynomial k)):=
 (∀G,Atom R G→(index G≤12∧G.totalDegree≤broad.limit (index G))→priority H.totalDegree (index H)<priority G.totalDegree (index G) →
  (hits f y G).card≤primary.price (index G)) ∧
 (∀G,Atom R G→G.totalDegree=H.totalDegree→index G=index H →
  (hits f y G).card≤(hits f y H).card)
end Aster71.Raw
end
end
