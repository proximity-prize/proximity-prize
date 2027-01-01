import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.MixCells103_0Row2
import ProximityPrize.SubmissionLower.FourthEquation18
import ProximityPrize.SubmissionLower.GraphPass18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
def cutRidge:Cuts:=⟨31,37,54,58,63,74,by decide,by decide,by decide,by decide⟩
theorem RidgeVolumeA:Tilt.volume 303 132 31 58 63 381 132145 (225*178295-0)=246538832691580:=
 facetVolume Dp Dp Dp Kq
theorem RidgeVolumeB:Tilt.volume 303 132 37 54 74 381 132145 (225*178295-0)=263126411262455:=
 facetVolume Dp Dp Dp Kq
theorem RidgeVolumeI:Tilt.volume 303 132 31 54 63 381 132145 (225*178295-0)=244602989723105:=
 facetVolume Dp Dp Dp Kq
theorem RidgeVolume:volume 303 132 cutRidge 381 132145 (225*178295-0)=265062254230930:=by
 have h:=volumeSplit 303 132 cutRidge 381 132145 (225*178295-0)
 rw[show cutRidge.z=31 from rfl,show cutRidge.zBound=37 from rfl,
  show cutRidge.p=54 from rfl,show cutRidge.P=58 from rfl,
  show cutRidge.r=63 from rfl,show cutRidge.R=74 from rfl,
  RidgeVolumeA,RidgeVolumeB,RidgeVolumeI] at h
 exact splitSolve h Kq
theorem nf6d:Tilt.bill 303 132 31 58 63 381 225=941156687:=by
 have hg:Guards 303 132 31 58 63 54 225:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 303 132 31 58 63 225:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=941156687) (C:=65105831) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 303+132-54=381 from rfl] at hbill
 exact hbill
theorem nf6e:Tilt.bill 303 132 37 54 74 381 225=1003849205:=by
 have hg:Guards 303 132 37 54 74 54 225:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 303 132 37 54 74 225:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=1003849205) (C:=13368267) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 303+132-54=381 from rfl] at hbill
 exact hbill
theorem nf6f:Tilt.bill 303 132 31 54 63 381 225=933875346:=by
 have hg:Guards 303 132 31 54 63 54 225:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 303 132 31 54 63 225:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=933875346) (C:=59971680) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 303+132-54=381 from rfl] at hbill
 exact hbill
theorem nf6c:bill 303 132 cutRidge 381 225=1011130546:=by
 have h:=billSplit 303 132 cutRidge 381 225
 rw[show cutRidge.z=31 from rfl,show cutRidge.zBound=37 from rfl,
  show cutRidge.p=54 from rfl,show cutRidge.P=58 from rfl,
  show cutRidge.r=63 from rfl,show cutRidge.R=74 from rfl,
  nf6d,nf6e,nf6f] at h
 exact splitSolve h Kq
theorem rankRidge[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  448380306≤finrank k (vault pin msg 225 303 132 132 132145 (225*178295)):=
 facetBound (cutFrame:=cutRidge) pin msg hi Dp nf6c RidgeVolume Kq
end Aster71.Bevel.Tilt.Mix
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k ι:Type} [Field k][Fintype ι]
/-- A joint form for arbitrary received values on 262144 sites. -/
theorem njy9(pin msg:ι→k)(hi:Fintype.card ι=262144):
  ∃F:Form k,F≠0∧F.totalDegree≤303∧Raw.index F≤132 ∧
   altitude 132145 F<225*178295∧accepts pin msg 225 F:=by
 have h:=Aster71.Bevel.Tilt.Mix.rankRidge pin msg hi
 have hpos:∃F∈vault pin msg 225 303 132 132 132145 (225*178295),F≠0:=by
  by_contra! hn
  have he:vault pin msg 225 303 132 132 132145 (225*178295)= ⊥ :=
   eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (hn F hF)
  rw[he,finrank_bot] at h
  omega
 obtain⟨F,hF,hn⟩:=hpos
 obtain⟨h₁,h₂⟩:=mem_vault.mp hF
 obtain⟨h₃,h₄⟩:=(physical_iff (by decide:0<225*178295)).mp h₁
 exact⟨F,hn,(full_box.mp h₃).1,(full_box.mp h₃).2,h₄,h₂⟩
variable[CharP k 2130706433]
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- The same form works for every polynomial of degree at most 131071+1074
with at least 178295 agreements, independently of the number of labels. -/
theorem nfi2(pin msg:ι→k)(hi:Fintype.card ι=262144)(inj:Function.Injective pin):
  ∃F:Form k,F≠0∧F.totalDegree≤303∧Raw.index F≤132 ∧
   altitude 132145 F<225*178295∧accepts pin msg 225 F ∧
   ∀(P:Polynomial k) (J:Finset ι),P.natDegree≤132145 →
    178295≤J.card→(∀i∈J,P.eval (pin i)=msg i) →
    eval (point E P) (toE F)=0:=by
 obtain⟨F,hF,hb,hw,ht,ha⟩:=njy9 pin msg hi
 refine⟨F,hF,hb,hw,ht,ha,?_⟩
 intro P J hp hc hx
 obtain⟨T,hsub,hn⟩:=Finset.exists_subset_card_eq hc
 rw[←aeval_eq_eval, ←thick_one]
 exact order_at (j:=0) (g:=46150) inj hp hn (fun i hi=>hx i (hsub hi))
  (by rw[mul_zero,add_zero,hn];exact ht) ha
end Aster71.Contact
end
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a3(d:ℕ):=([130932492470,111979191675,94111902950,77777596715,62644015005,49168540720,37008899850,26217572745,16847279800,8952302905,2589038270,0]:List ℕ)[d]?.getD 0
def b3(d:ℕ):=([443402,393222,343143,294928,247249,202260,158772,117368,78737,43682,13147,0]:List ℕ)[d]?.getD 0
def good3(d:ℕ):Prop:=extra.subrow 3 (extra.area 3) d=a3 d∧extra.subrow 3 (extra.cost 3) d=b3 d
instance (d:ℕ):Decidable (good3 d):=by unfold good3;infer_instance
theorem nu6z:good3 0 :=Kq
theorem nu6A:good3 1 :=Kq
theorem nu6D:good3 2 :=Kq
theorem nu6E:good3 3 :=Kq
theorem nu6F:good3 4 :=Kq
theorem nu6G:good3 5 :=Kq
theorem nu6H:good3 6 :=Kq
theorem nu6I:good3 7 :=Kq
theorem nu6J:good3 8 :=Kq
theorem nu6K:good3 9 :=Kq
theorem nu6B:good3 10 :=Kq
theorem nu6C:good3 11 :=Kq
theorem layer3:extra.size 3=618228833105∧extra.bill 3=2335910:=by
 have ht (d:ℕ) (hd:d<12):good3 d:=by
  interval_cases d
  · exact nu6z
  · exact nu6A
  · exact nu6D
  · exact nu6E
  · exact nu6F
  · exact nu6G
  · exact nu6H
  · exact nu6I
  · exact nu6J
  · exact nu6K
  · exact nu6B
  · exact nu6C
 have hh:=tabulate extra 3 a3 b3 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a4(d:ℕ):=([106740798580,89349255450,73133253830,58550044475,45257221230,33722579475,23593591840,14923588225,7767907680,2184003575,0]:List ℕ)[d]?.getD 0
def b4(d:ℕ):=([363696,316336,269320,224587,180925,140673,102749,67875,36898,10800,0]:List ℕ)[d]?.getD 0
def good4(d:ℕ):Prop:=extra.subrow 4 (extra.area 4) d=a4 d∧extra.subrow 4 (extra.cost 4) d=b4 d
instance (d:ℕ):Decidable (good4 d):=by unfold good4;infer_instance
theorem nu6L:good4 0 :=Kq
theorem nu6M:good4 1 :=Kq
theorem nu6O:good4 2 :=Kq
theorem nu6P:good4 3 :=Kq
theorem nu6Q:good4 4 :=Kq
theorem nu6R:good4 5 :=Kq
theorem nu6S:good4 6 :=Kq
theorem nu6T:good4 7 :=Kq
theorem nu6U:good4 8 :=Kq
theorem nu6V:good4 9 :=Kq
theorem nu6N:good4 10 :=Kq
theorem layer4:extra.size 4=455222244360∧extra.bill 4=1713859:=by
 have ht (d:ℕ) (hd:d<11):good4 d:=by
  interval_cases d
  · exact nu6L
  · exact nu6M
  · exact nu6O
  · exact nu6P
  · exact nu6Q
  · exact nu6R
  · exact nu6S
  · exact nu6T
  · exact nu6U
  · exact nu6V
  · exact nu6N
 have hh:=tabulate extra 4 a4 b4 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a5(d:ℕ):=([84443718905,68759432950,54340217945,41653737125,30347304000,20899498620,12949155700,6552671450,1768556400,0]:List ℕ)[d]?.getD 0
def b5(d:ℕ):=([290523,246255,202736,162087,123206,88623,57364,30323,8522,0]:List ℕ)[d]?.getD 0
def good5(d:ℕ):Prop:=extra.subrow 5 (extra.area 5) d=a5 d∧extra.subrow 5 (extra.cost 5) d=b5 d
instance (d:ℕ):Decidable (good5 d):=by unfold good5;infer_instance
theorem nu6W:good5 0 :=Kq
theorem nu6X:good5 1 :=Kq
theorem nu6Y:good5 2 :=Kq
theorem nu6Z:good5 3 :=Kq
theorem nu60:good5 4 :=Kq
theorem nu61:good5 5 :=Kq
theorem nu62:good5 6 :=Kq
theorem nu63:good5 7 :=Kq
theorem nu64:good5 8 :=Kq
theorem nu65:good5 9 :=Kq
theorem layer5:extra.size 5=321714293095∧extra.bill 5=1209639:=by
 have ht (d:ℕ) (hd:d<10):good5 d:=by
  interval_cases d
  · exact nu6W
  · exact nu6X
  · exact nu6Y
  · exact nu6Z
  · exact nu60
  · exact nu61
  · exact nu62
  · exact nu63
  · exact nu64
  · exact nu65
 have hh:=tabulate extra 5 a5 b5 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a6(d:ℕ):=([64260427725,50428898455,37951969575,27307875920,18134368070,10923321500,5306197780,1342564600]:List ℕ)[d]?.getD 0
def b6(d:ℕ):=([223973,183264,143869,108097,74951,47178,23942,6308]:List ℕ)[d]?.getD 0
def good6(d:ℕ):Prop:=extra.subrow 6 (extra.area 6) d=a6 d∧extra.subrow 6 (extra.cost 6) d=b6 d
instance (d:ℕ):Decidable (good6 d):=by unfold good6;infer_instance
theorem nu66:good6 0 :=Kq
theorem nu67:good6 1 :=Kq
theorem nu68:good6 2 :=Kq
theorem nu69:good6 3 :=Kq
theorem nu7a:good6 4 :=Kq
theorem nu7b:good6 5 :=Kq
theorem nu7c:good6 6 :=Kq
theorem nu7d:good6 7 :=Kq
theorem layer6:extra.size 6=215655623625∧extra.bill 6=811582:=by
 have ht (d:ℕ) (hd:d<8):good6 d:=by
  interval_cases d
  · exact nu66
  · exact nu67
  · exact nu68
  · exact nu69
  · exact nu7a
  · exact nu7b
  · exact nu7c
  · exact nu7d
 have hh:=tabulate extra 6 a6 b6 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a7(d:ℕ):=([46409967175,34576694100,24187790900,15733943745,8845424900,4028090235,905896030]:List ℕ)[d]?.getD 0
def b7(d:ℕ):=([164414,127905,93437,63520,37290,17740,4153]:List ℕ)[d]?.getD 0
def good7(d:ℕ):Prop:=extra.subrow 7 (extra.area 7) d=a7 d∧extra.subrow 7 (extra.cost 7) d=b7 d
instance (d:ℕ):Decidable (good7 d):=by unfold good7;infer_instance
theorem nu7e:good7 0 :=Kq
theorem nu7f:good7 1 :=Kq
theorem nu7g:good7 2 :=Kq
theorem nu7h:good7 3 :=Kq
theorem nu7i:good7 4 :=Kq
theorem nu7j:good7 5 :=Kq
theorem nu7k:good7 6 :=Kq
theorem layer7:extra.size 7=134687807085∧extra.bill 7=508459:=by
 have ht (d:ℕ) (hd:d<7):good7 d:=by
  interval_cases d
  · exact nu7e
  · exact nu7f
  · exact nu7g
  · exact nu7h
  · exact nu7i
  · exact nu7j
  · exact nu7k
 have hh:=tabulate extra 7 a7 b7 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a8(d:ℕ):=([31111274220,21422660350,13271440975,7162282660,2717952380,458418545]:List ℕ)[d]?.getD 0
def b8(d:ℕ):=([112382,80905,52377,29553,11701,2052]:List ℕ)[d]?.getD 0
def good8(d:ℕ):Prop:=extra.subrow 8 (extra.area 8) d=a8 d∧extra.subrow 8 (extra.cost 8) d=b8 d
instance (d:ℕ):Decidable (good8 d):=by unfold good8;infer_instance
theorem nu7l:good8 0 :=Kq
theorem nu7m:good8 1 :=Kq
theorem nu7n:good8 2 :=Kq
theorem nu7o:good8 3 :=Kq
theorem nu7p:good8 4 :=Kq
theorem nu7q:good8 5 :=Kq
theorem layer8:extra.size 8=76144029130∧extra.bill 8=288970:=by
 have ht (d:ℕ) (hd:d<6):good8 d:=by
  interval_cases d
  · exact nu7l
  · exact nu7m
  · exact nu7n
  · exact nu7o
  · exact nu7p
  · exact nu7q
 have hh:=tabulate extra 8 a8 b8 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a0(d:ℕ):=([212681534455,189915957725,167967804745,147253997800,127471930625,109048541550,91671604700,75393600425,60267009075,46344311000,33677986550,22320516075,12324406900,3742988925,0,0]:List ℕ)[d]?.getD 0
def b0(d:ℕ):=([723338,664552,606102,549259,492311,436893,381459,326178,271325,217281,164533,113679,65438,20652,0,0]:List ℕ)[d]?.getD 0
def good0(d:ℕ):Prop:=extra.subrow 0 (extra.area 0) d=a0 d∧extra.subrow 0 (extra.cost 0) d=b0 d
instance (d:ℕ):Decidable (good0 d):=by unfold good0;infer_instance
theorem portion_0_0:good0 0 :=Kq
theorem portion_0_1:good0 1 :=Kq
theorem portion_0_2:good0 2 :=Kq
theorem portion_0_3:good0 3 :=Kq
theorem portion_0_4:good0 4 :=Kq
theorem portion_0_5:good0 5 :=Kq
theorem portion_0_6:good0 6 :=Kq
theorem portion_0_7:good0 7 :=Kq
theorem portion_0_8:good0 8 :=Kq
theorem portion_0_9:good0 9 :=Kq
theorem portion_0_10:good0 10 :=Kq
theorem portion_0_11:good0 11 :=Kq
theorem portion_0_12:good0 12 :=Kq
theorem portion_0_13:good0 13 :=Kq
theorem portion_0_14:good0 14 :=Kq
theorem portion_0_15:good0 15 :=Kq
theorem layer0:extra.size 0=1300082190550∧extra.bill 0=5033000:=by
 have ht (d:ℕ) (hd:d<16):good0 d:=by
  interval_cases d
  · exact portion_0_0
  · exact portion_0_1
  · exact portion_0_2
  · exact portion_0_3
  · exact portion_0_4
  · exact portion_0_5
  · exact portion_0_6
  · exact portion_0_7
  · exact portion_0_8
  · exact portion_0_9
  · exact portion_0_10
  · exact portion_0_11
  · exact portion_0_12
  · exact portion_0_13
  · exact portion_0_14
  · exact portion_0_15
 have hh:=tabulate extra 0 a0 b0 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a1(d:ℕ):=([184122365050,162482047455,141748683050,122349078020,103970874345,87051026400,71267424410,56672548725,43318879695,31258897670,20545083000,11230156080,3368398800,0,0]:List ℕ)[d]?.getD 0
def b1(d:ℕ):=([622841,567130,511516,457428,403288,350898,298837,247412,197036,148228,101614,57937,18068,0,0]:List ℕ)[d]?.getD 0
def good1(d:ℕ):Prop:=extra.subrow 1 (extra.area 1) d=a1 d∧extra.subrow 1 (extra.cost 1) d=b1 d
instance (d:ℕ):Decidable (good1 d):=by unfold good1;infer_instance
theorem portion_1_0:good1 0 :=Kq
theorem portion_1_1:good1 1 :=Kq
theorem portion_1_2:good1 2 :=Kq
theorem portion_1_3:good1 3 :=Kq
theorem portion_1_4:good1 4 :=Kq
theorem portion_1_5:good1 5 :=Kq
theorem portion_1_6:good1 6 :=Kq
theorem portion_1_7:good1 7 :=Kq
theorem portion_1_8:good1 8 :=Kq
theorem portion_1_9:good1 9 :=Kq
theorem portion_1_10:good1 10 :=Kq
theorem portion_1_11:good1 11 :=Kq
theorem portion_1_12:good1 12 :=Kq
theorem portion_1_13:good1 13 :=Kq
theorem portion_1_14:good1 14 :=Kq
theorem layer1:extra.size 1=1039385462700∧extra.bill 1=3982233:=by
 have ht (d:ℕ) (hd:d<15):good1 d:=by
  interval_cases d
  · exact portion_1_0
  · exact portion_1_1
  · exact portion_1_2
  · exact portion_1_3
  · exact portion_1_4
  · exact portion_1_5
  · exact portion_1_6
  · exact portion_1_7
  · exact portion_1_8
  · exact portion_1_9
  · exact portion_1_10
  · exact portion_1_11
  · exact portion_1_12
  · exact portion_1_13
  · exact portion_1_14
 have hh:=tabulate extra 1 a1 b1 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
def a2(d:ℕ):=([156799494150,136429935200,117056858880,99117087420,82288378900,67017835885,52973332555,40207349260,28772366350,18720891150,10106253560,2983792630,0,0]:List ℕ)[d]?.getD 0
def b2(d:ℕ):=([529661,476764,423885,372617,321510,272539,224402,177544,132516,89975,50690,15568,0,0]:List ℕ)[d]?.getD 0
def good2(d:ℕ):Prop:=extra.subrow 2 (extra.area 2) d=a2 d∧extra.subrow 2 (extra.cost 2) d=b2 d
instance (d:ℕ):Decidable (good2 d):=by unfold good2;infer_instance
theorem nu6l:good2 0 :=Kq
theorem nu6m:good2 1 :=Kq
theorem nu6r:good2 2 :=Kq
theorem nu6s:good2 3 :=Kq
theorem nu6t:good2 4 :=Kq
theorem nu6u:good2 5 :=Kq
theorem nu6v:good2 6 :=Kq
theorem nu6w:good2 7 :=Kq
theorem nu6x:good2 8 :=Kq
theorem nu6y:good2 9 :=Kq
theorem nu6n:good2 10 :=Kq
theorem nu6o:good2 11 :=Kq
theorem nu6p:good2 12 :=Kq
theorem nu6q:good2 13 :=Kq
theorem layer2:extra.size 2=812473575940∧extra.bill 2=3087671:=by
 have ht (d:ℕ) (hd:d<14):good2 d:=by
  interval_cases d
  · exact nu6l
  · exact nu6m
  · exact nu6r
  · exact nu6s
  · exact nu6t
  · exact nu6u
  · exact nu6v
  · exact nu6w
  · exact nu6x
  · exact nu6y
  · exact nu6n
  · exact nu6o
  · exact nu6p
  · exact nu6q
 have hh:=tabulate extra 2 a2 b2 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.extra
theorem surplus:262144*(∑i∈range 9,extra.bill i) < ∑i∈range 9,extra.size i:=by
 simp only[sum_range_succ,sum_range_zero,layer0.1,layer0.2,layer1.1,layer1.2,layer2.1,layer2.2,layer3.1,layer3.2,layer4.1,layer4.2,layer5.1,layer5.2,layer6.1,layer6.2,layer7.1,layer7.2,layer8.1,layer8.2]
 decide
end Aster71.Contact.Mix.Quota.extra
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16QuinticPick
set_option linter.all false
set_option Elab.async false
section UnitQuinticProof
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open ProximityPrize.Benchmark Koala73.Protocol Fourth
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{P:Polynomial k}{V:Fin 9→Form k}
variable[CharP k 2130706433]
def deg(i:ℕ):=95-i
def wt(i:ℕ):=47-4*i
def ceiling(i:ℕ):=71*178295-i*132145
def evaluate(P:Polynomial k)(V:Fin 9→Form k):=
 ∑i:Fin 9,(-Fourth.last P)^i.val*24^(8-i.val)*eval (state P) (V i)
theorem read_five(hp:P.eval α=β)
  (hF:∀y:Form k,lineX α^71∣ ∑i:Fin 9,
    (xx 3+lineX α*y)^i.val*tube α β (V i)):
  localX α^71∣evaluate P V:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
 have ht (U:Form k):eval y (tube α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[tube_C,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,tube_X,eval_X]
   congr 1
   fin_cases i<;>simp[lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
 have he:localX α∣24*y 3+Fourth.last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 obtain⟨z,hz⟩:=he
 let w:=Polynomial.C (24:k)⁻¹
 have hn:(24:k)≠0:=by
  simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
 have hw:24*w=1:=by
  rw[show w=Polynomial.C (24:k)⁻¹ by rfl,←map_ofNat (Polynomial.C (R:=k)),←map_mul,
   mul_inv_cancel₀ hn,map_one]
 let r:= -(w*z)
 have hs: -(Fourth.last P)=24*(y 3+localX α*r):=by
  change -Fourth.last P=24*(y 3+localX α * -(w*z))
  calc
   _=24*y 3-localX α*z:=by rw[←hz];ring
   _=24*y 3-localX α*(24*w)*z:=by rw[hw,mul_one]
   _=_:=by ring
 have hy:=map_dvd (eval y) (hF (cc r))
 rw[map_pow,lineX,eval_C,map_sum] at hy
 convert dvd_mul_of_dvd_right hy ((24:Polynomial k)^8) using 1
 unfold evaluate
 rw[mul_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[hs,map_mul,map_pow,map_add,eval_X,map_mul,eval_C,eval_C,ht,mul_pow]
 conv_rhs=>lhs;rw[show 8=i.val+(8-i.val) by omega,pow_add]
 ring
theorem vanishing(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145)
  (hV:∀i:Fin 9,altitude 132145 (V i)<ceiling i)
  (h:∀a (y:Form k),lineX (grid ρ a)^71∣ ∑i:Fin 9,
    (xx 3+lineX (grid ρ a)*y)^i.val*tube (grid ρ a) (word ρ fam a) (V i))
  {z:K}(hz:z∈fam.labels):evaluate ((fam.g z).map ρ) V=0:=by
 let P:=(fam.g z).map ρ
 have hd:P.natDegree≤132145:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 have he:(-(Fourth.last P)).natDegree≤132145:=by
  rw[Polynomial.natDegree_neg]
  exact(Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
 by_contra ht
 obtain⟨s,hs,hq⟩:=chosen ρ fam hz
 have hb:=roots_bound (J:=s) (μ:=fun _=>71) (grid_inj ρ) ht
  (fun i hi=>read_five (hq i hi) (h i))
 rw[sum_const,hs,smul_eq_mul] at hb
 have ha:(evaluate P V).natDegree≤71*178295-1:=by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have h₀:(24:Polynomial k).natDegree≤0:=by
   rw[←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (Polynomial.natDegree_mul_le.trans
   (Nat.add_le_add (Polynomial.natDegree_pow_le_of_le i.val he)
    (Polynomial.natDegree_pow_le_of_le (8-i.val) h₀))) (read_degree hd (V i))).trans ?_)
  have hi:=hV i
  unfold ceiling at hi
  omega
 exact absurd (hb.trans ha) (by decide)
structure Result(ρ:K →+* k) (fam:Family) (V:Fin 9→Form k):Prop where
 live:∃i,V i≠0
 bounds:∀i:Fin 9,(V i).totalDegree≤deg i∧Raw.index (V i)≤wt i
 heights:∀i:Fin 9,altitude 132145 (V i)<ceiling i
 hits:∀z∈fam.labels,evaluate ((fam.g z).map ρ) V=0
theorem exists_equation(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145):
  ∃V,Result ρ fam V:=by
 obtain⟨V,hV,ne,hit⟩:=Mix.Quota.interpolate (T:=Mix.Quota.extra) (grid ρ) (word ρ fam) IRSProfile.card_index Mix.Quota.extra.surplus
 have hc (i:Fin 9):0<ceiling i:=by unfold ceiling;omega
 have hv (i:Fin 9):=(physical_iff (show 0<Mix.Quota.extra.ceiling i.val from hc i)).mp (Mix.Quota.collect_physical (T:=Mix.Quota.extra) (i:=i.val) (x:=V i) (hV i))
 have heights (i:Fin 9):=(hv i).2
 refine⟨V,ne,?_,heights,fun _ hz=>vanishing ρ fam fit heights hit hz⟩
 intro i
 have hw:13-i.val≤wt i:=by unfold wt;omega
 exact full_box.mp (box_mono le_rfl le_rfl hw (hv i).1)
end Aster71.Contact.JointSeed.Quintic
end
end UnitQuinticProof
end PartP16QuinticPick
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
/- Argument for degeneration of the two relations adapted from
espitau #1015, P16QuinticRelation and P16BevelPoint. -/
set_option linter.all false
set_option Elab.async false
section UnitQuinticFirst
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E}{x:Coord→E}{w:Coord→ℕ}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {a b c s v l m n:ℕ}
section
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {ρ:K →+* k}{A Q:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Result.bounds(h:Result ρ f A Q):Bounds (toE A) (toE Q):=by
 refine⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
 · rw[base_degree];exact h.left.1
 · have hh:=h.left.2
   rw[←base_index (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
 · rw[base_degree];exact h.right.1
 · have hh:=h.right.2
   rw[←base_index (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
theorem Result.law(h:Result ρ f A Q)(hd:NaturalDeriv k d):
  ∀z∈f.labels,24*eval (jets z) (toE A)=eval (jets z) (toE Q)*d (jets z 3):=by
 intro z hz
 let L:=(f.g z).map ρ
 change 24*eval (point E L) (toE A)=eval (point E L) (toE Q) *
   d (algebraMap (Polynomial k) E (state L 3))
 rw[read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
  ←map_mul,←map_mul]
 exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Aster71.Contact.JointSeed.Fourth
end
end UnitQuinticFirst
section UnitQuinticStarter
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
variable{p q:ℕ}
structure Launch18(ρ:K →+* k) (fam:Family) (F:Form k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop where
 ne:F≠0
 low:F.totalDegree≤303
 thin:Raw.index F≤132
 head:altitude 132145 F<225*178295
 vanishes:∀z∈fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F)=0
theorem npy4(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145):
  ∃F:Form k,Launch18 ρ fam F E:=by
 obtain⟨F,hF,hd,hw,ha,_,hit⟩:=nfi2 (E:=E) (grid ρ) (word ρ fam)
  IRSProfile.card_index (grid_inj ρ)
 refine⟨F,⟨hF,hd,hw,ha,fun z hz=> ?_⟩⟩
 obtain⟨s,hs,hh⟩:=chosen ρ fam hz
 exact hit ((fam.g z).map ρ) s ((Polynomial.natDegree_map_le ..).trans (fit z hz)) hs.ge hh
namespace JointSeed.Quintic
def convertField(E:Type)[Field E][Algebra (Polynomial k) E]
  (V:Fin 9→Form k)(i:ℕ):MvPolynomial Coord E:=
 if hi:i<9 then MvPolynomial.C ((24:E)^(8-i))*MvPolynomial.map (algebraMap (Polynomial k) E) (V ⟨i,hi⟩) else 0
theorem scalar_nonzero:(24:E)≠0:=by
 simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr Dp
variable{V:Fin 9→Form k}
theorem Result.extra(h:Result ρ fam V)(d:Derivation ℤ E E)(hd:NaturalDeriv k d)
  (hl:∃i:Fin 9,0< i.val∧V i≠0):Pole.Extra d jets fam.labels (convertField E V) 47:=by
 refine⟨?_,?_,?_,?_⟩
 · obtain⟨i,h₁,h₂⟩:=hl
   have hg:toE (V i)≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr h₂
   refine⟨i,h₁,i.isLt,?_⟩
   rw[convertField,dif_pos i.isLt]
   exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ scalar_nonzero)) hg
 · intro i hi
   rw[convertField,dif_pos hi]
   refine(totalDegree_mul ..).trans ?_
   rw[totalDegree_C,zero_add,base_degree]
   exact(h.bounds ⟨i,hi⟩).1.trans (by unfold deg;omega)
 · intro i hi
   rw[convertField,dif_pos hi]
   have hw:=(h.bounds ⟨i,hi⟩).2
   rw[←base_index (E:=E)] at hw
   exact(WeightCap.const (w:=(Fin.val:Coord→ℕ)) ((24:E)^(8-i))).mul
    (show WeightCap Fin.val (47-4*i) (toE (V ⟨i,hi⟩)) from
     fun _ ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw) |>.mono (by rw[zero_add];omega)
 intro z hz
 let L:=(fam.g z).map ρ
 have he:=congrArg ν (h.hits z hz)
 rw[map_zero,evaluate,map_sum] at he
 rw[←he,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun i _=> ?_
 rw[convertField,dif_pos i.isLt,map_mul,eval_C]
 change (-d (ν (state L 3)))^i.val*((24:E)^(8-i.val)*eval (point E L) (toE (V i))) =
   ν ((-Fourth.last L)^i.val*24^(8-i.val)*eval (state L) (V i))
 rw[read_field,hd,map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,Fourth.last,mul_assoc]
theorem Result.small(h:Result ρ fam V)
  (hl:¬∃i:Fin 9,0< i.val∧V i≠0):Launch18 ρ fam (V 0) E:=by
 push Not at hl
 have hn:V 0≠0:=by
  obtain⟨i,h₀⟩:=h.live
  have hi:i=0:=by
   by_contra hb
   exact h₀ (hl i (by omega))
  exact hi ▸ h₀
 refine⟨hn,(h.bounds 0).1.trans Dp,(h.bounds 0).2.trans Dp,
  (h.heights 0).trans Dp,?_⟩
 intro z hz
 let L:=(fam.g z).map ρ
 have he:=h.hits z hz
 unfold evaluate at he
 rw[Fin.sum_univ_succ] at he
 have h₀ (i:Fin 8):V i.succ=0:=hl i.succ (by simp)
 have he':(24:Polynomial k)^8*eval (state L) (V 0)=0:=by simpa[h₀] using he
 have ht:=congrArg (algebraMap (Polynomial k) E) he'
 rw[map_mul,map_pow,map_ofNat,map_zero] at ht
 change eval (point E L) (toE (V 0))=0
 rw[read_field]
 exact(mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ scalar_nonzero)
end JointSeed.Quintic
open JointSeed.Fourth
def MotionData(g:MidConcrete k fam jets):Prop:=
 ∃(X₀ Y₀:MvPolynomial Coord E) (w:ℕ),Bounds X₀ Y₀∧Y₀≠0∧PolyBox k w Y₀ ∧
  w≤1100000000∧ ∀z∈fam.labels,24*eval (jets z) X₀=eval (jets z) Y₀*g.d (jets z 3)
set_option maxHeartbeats 3200000 in
theorem fast_launch(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145)(g:MidConcrete k fam (fieldJet E ρ fam)):
  ∃F,Launch18 ρ fam F E∧((F.totalDegree≤233∧Raw.index F≤103)∨MotionData (ρ:=ρ) g):=by
 obtain⟨A,Q,h⟩:=exists_equation ρ fam fit
 by_cases hQ:Q=0
 · subst Q
   have hn:A≠0:=h.live.resolve_right (by simp)
   refine⟨A,⟨hn,h.left.1.trans Dp,h.left.2.trans Dp,h.fh.trans Dp,?_⟩,
    Or.inl h.left⟩
   intro z hz
   have hh:=h.law g.properties.deriv z hz
   rw[map_zero,map_zero,zero_mul] at hh
   have h₂:(24:E)≠0:=by
    simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr Dp
   exact(mul_eq_zero.mp hh).resolve_left h₂
 obtain⟨F,hF⟩:=npy4 (E:=E) ρ fam fit
 have hQ':toE Q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _
  (IsFractionRing.injective (Polynomial k) E))).mpr hQ
 exact⟨F,hF,Or.inr ⟨toE A,toE Q,173*178295-132145,h.bounds,hQ',
  polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩
def MoreData(g:MidConcrete k fam jets):Prop:=
 ∃V,Pole.Extra g.d jets fam.labels V 47
theorem complete_launch(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145)
  (g:MidConcrete k fam (fieldJet E ρ fam)):
  ∃F,Launch18 ρ fam F E ∧
   ((F.totalDegree≤97∧Raw.index F≤47)∨(MoreData (ρ:=ρ) g ∧
    ((F.totalDegree≤233∧Raw.index F≤103)∨MotionData (ρ:=ρ) g))):=by
 obtain⟨V,hV⟩:=JointSeed.Quintic.exists_equation ρ fam fit
 by_cases hl:∃i:Fin 9,0< i.val∧V i≠0
 · obtain⟨F,hF,hm⟩:=fast_launch ρ fam fit g
   exact⟨F,hF,Or.inr ⟨⟨_,hV.extra g.d g.properties.deriv hl⟩,hm⟩⟩
 exact⟨V 0,hV.small (E:=E) hl,Or.inl ⟨(hV.bounds 0).1.trans Dp,(hV.bounds 0).2⟩⟩
end Aster71.Contact
end
end UnitQuinticStarter
end
