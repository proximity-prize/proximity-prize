import ProximityPrize.SubmissionLower.FixedManyScene19
import ProximityPrize.SubmissionLower.FixedShiftGlide19
import ProximityPrize.SubmissionLower.OrchardGround19
import ProximityPrize.SubmissionLower.FixedShiftDirect19
set_option autoImplicit false
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
namespace Aster71.Layers
def nab3:List Anchor19:=[
 ⟨8,8,72476,45979,-753170,6832,783,115457457,false⟩,
 ⟨11,7,50668,23280,-766167,28731,783,60890217,false⟩,
 ⟨16,6,46935,17716,-755215,32555,783,46891438,false⟩,
 ⟨4,9,37081,9877,-802271,41878,783,40025504,false⟩,
 ⟨10,9,23652,-4116,-798078,54963,783,19209083,false⟩,
 ⟨13,9,18808,-9618,-795090,59549,783,11886986,false⟩,
 ⟨16,10,11891,-14892,-793196,65687,783,14520853,false⟩,
 ⟨20,11,1992,-24182,-791347,74721,1175,8486167,false⟩,
 ⟨21,11,0,-26268,-790402,76627,914,6525933,false⟩,
 ⟨22,11,1220,-25142,-786245,75321,1175,9378679,false⟩,
 ⟨23,10,6976,-20371,-777552,70000,783,17159210,false⟩,
 ⟨29,10,1709,-26296,-765197,74751,783,18595646,false⟩,
 ⟨36,9,7443,-21923,-738904,68936,783,33319455,false⟩,
 ⟨5,12,7715,-16910,-831637,69595,1175,9228322,false⟩,
 ⟨9,12,5886,-18833,-821718,71252,1175,11632293,false⟩,
 ⟨10,12,4081,-20732,-820586,72971,1175,8866132,false⟩,
 ⟨11,12,23640,-1267,-797111,53326,1175,66394189,false⟩,
 ⟨11,13,2302,-22184,-819428,74143,1175,14823656,false⟩,
 ⟨12,12,21835,-3166,-795979,55045,1175,63698326,false⟩,
 ⟨12,13,543,-24037,-818250,75816,1175,10554391,false⟩,
 ⟨13,12,18297,-6892,-796580,58497,1175,55991199,false⟩,
 ⟨13,13,0,-24768,-815856,76273,1175,12807169,false⟩,
 ⟨15,12,8282,-17095,-800721,68340,1175,28648845,false⟩,
 ⟨15,13,0,-24956,-809982,76101,1175,16434909,false⟩,
 ⟨17,12,0,-25471,-804108,76450,1175,11749942,false⟩,
 ⟨18,12,0,-25659,-801171,76364,1175,14209566,false⟩,
 ⟨20,12,0,-25941,-795297,76192,1175,17880639,false⟩,
 ⟨23,12,0,-26505,-786486,75934,1175,23217546,false⟩,
 ⟨29,12,0,-27163,-768864,75418,1175,33825215,false⟩,
 ⟨36,12,-630,-30143,-748935,75446,1175,48365646,false⟩,
 ⟨5,14,0,-23877,-841310,76440,1534,12557200,false⟩,
 ⟨7,14,0,-24253,-836415,76268,1534,17108386,false⟩,
 ⟨8,15,0,-23456,-833478,75661,1534,25265802,false⟩,
 ⟨10,15,0,-23832,-827604,75489,1534,29584011,false⟩,
 ⟨14,14,0,-24629,-815856,75666,1534,31282059,false⟩,
 ⟨18,14,0,-25569,-804108,75322,1534,39890653,false⟩,
 ⟨28,14,0,-26321,-774738,74462,1534,57120838,false⟩,
 ⟨36,14,-630,-28643,-751872,74404,1534,79560259,false⟩,
 ⟨54,14,-630,-30339,-699006,72856,1534,112916912,false⟩,
 ⟨6,17,0,-23084,-841310,74791,1534,48963422,false⟩,
 ⟨9,17,0,-23366,-834457,74533,1534,54846551,false⟩,
 ⟨11,19,0,-22524,-828583,73319,1534,74280126,false⟩,
 ⟨18,17,0,-23930,-808024,73759,1534,73499625,false⟩,
 ⟨24,17,0,-25058,-790402,73243,1534,85160814,false⟩,
 ⟨36,17,-630,-27380,-755788,72841,1534,104355541,false⟩,
 ⟨54,17,-630,-30780,-702922,71293,1534,134301741,false⟩,
 ⟨7,21,0,-21024,-841310,72621,1534,91794921,false⟩,
 ⟨9,24,0,-19761,-838373,70886,1534,112597794,false⟩,
 ⟨9,25,0,-19246,-839352,70365,1534,124864590,false⟩,
 ⟨10,25,0,-19340,-836415,70279,1534,126057531,false⟩,
 ⟨11,21,0,-21212,-830541,72277,1534,98631645,false⟩,
 ⟨11,23,0,-20464,-831520,71235,1534,108526917,false⟩,
 ⟨11,24,0,-19855,-833478,70714,1534,121112831,false⟩,
 ⟨12,24,0,-19949,-830541,70628,1534,122445427,false⟩,
 ⟨13,21,0,-21494,-824667,72105,1534,101443017,false⟩,
 ⟨13,24,0,-20043,-827604,70542,1534,124181978,false⟩,
 ⟨14,23,0,-20652,-822709,70977,1534,118963842,false⟩,
 ⟨14,24,0,-20231,-824667,70456,1534,126022943,false⟩,
 ⟨16,21,0,-22716,-815856,71847,1534,107144724,false⟩,
 ⟨16,23,0,-21028,-816835,70805,1534,122312950,false⟩,
 ⟨16,24,0,-20419,-818793,70284,1534,128462990,false⟩,
 ⟨18,24,0,-20607,-812919,70112,1534,130833861,false⟩,
 ⟨20,23,0,-21216,-807045,70461,1534,127266133,false⟩,
 ⟨22,23,0,-21404,-801171,70289,1534,129680729,false⟩,
 ⟨24,23,0,-21874,-795297,70117,1534,132716593,false⟩,
 ⟨29,21,0,-23374,-780612,70729,1534,126822370,false⟩,
 ⟨36,21,-630,-26072,-760683,70757,1534,130786221,false⟩,
 ⟨9,26,0,-18825,-841310,69844,1534,130377698,false⟩,
 ⟨10,26,0,-19013,-839352,69758,1534,132137742,false⟩,
 ⟨10,29,0,-17750,-841310,68195,1534,147338598,false⟩,
 ⟨12,26,0,-19295,-833478,69586,1534,135092032,false⟩,
 ⟨12,29,0,-18032,-836415,68023,1534,149382520,false⟩,
 ⟨15,26,0,-19483,-824667,69328,1534,138356304,false⟩,
 ⟨15,29,0,-18784,-827604,67765,1534,152961994,false⟩,
 ⟨17,26,0,-19671,-818793,69156,1534,140527482,false⟩,
 ⟨19,26,0,-20047,-812919,68984,1534,143388451,false⟩,
 ⟨23,26,0,-20329,-801171,68640,1534,147466506,false⟩,
 ⟨23,29,0,-19066,-804108,67077,1534,157247574,false⟩,
 ⟨26,26,0,-21269,-795297,68382,1534,151151048,false⟩,
 ⟨36,26,-630,-31858,-766557,68152,1534,159000440,false⟩,
 ⟨11,32,0,-16957,-841310,66546,1175,161276033,false⟩,
 ⟨12,35,0,-15694,-841310,64897,1175,169753220,false⟩,
 ⟨17,32,0,-17333,-828583,66030,1175,166134590,false⟩,
 ⟨21,32,0,-17709,-816835,65686,1175,169550263,false⟩,
 ⟨25,32,0,-18743,-805087,65342,1175,172709467,false⟩,
 ⟨36,32,-630,-21723,-782221,65026,1175,181773988,false⟩,
 ⟨13,39,0,-15796,-841310,62727,1175,183741557,false⟩,
 ⟨16,48,0,-11161,-841310,57780,1175,190469794,false⟩,
 ⟨27,48,-630,-13577,-824318,57464,1175,190991868,false⟩,
 ⟨171,48,-61328,-93340,-462088,105778,1175,237152402,false⟩,
 ⟨22,64,-2965,-10586,-844275,51893,750,175928057,false⟩,
 ⟨29,64,-2871,-8236,-839286,51197,750,212133933,false⟩,
 ⟨201,64,-66223,-98284,-397474,99757,750,242112111,false⟩,
 ⟨28,83,-13159,-27821,-854469,51672,750,212444567,false⟩,
 ⟨37,109,-25123,-26959,-866433,49316,750,242112111,false⟩,
 ⟨11,28,0,-20427,-841310,68630,1545,168429682,true⟩,
 ⟨14,28,0,-19299,-830541,68372,1545,167550244,true⟩,
 ⟨36,28,-630,-31760,-773410,67110,1325,208977012,true⟩,
 ⟨11,32,0,-17427,-841310,66546,1930,178386537,true⟩,
 ⟨15,33,0,-16442,-830541,65681,1545,196113588,true⟩,
 ⟨16,32,0,-17051,-827604,66116,1600,196228003,true⟩,
 ⟨18,33,0,-16724,-821730,65423,1545,198860793,true⟩,
 ⟨19,33,0,-16818,-818793,65337,1545,200248663,true⟩,
 ⟨20,33,0,-17480,-815856,65251,1270,210877853,true⟩,
 ⟨22,32,0,-18743,-809982,65600,1545,200611314,true⟩,
 ⟨13,35,0,-15412,-841310,64811,1545,196990301,true⟩,
 ⟨13,36,0,-14991,-838373,64290,1545,202332564,true⟩,
 ⟨14,35,0,-15506,-834457,64725,1545,199112667,true⟩,
 ⟨14,36,0,-15134,-841310,64204,1545,202887671,true⟩,
 ⟨13,37,0,-14570,-840331,63769,1545,203417854,true⟩,
 ⟨14,37,0,-14664,-836415,63683,1545,203857041,true⟩,
 ⟨14,38,0,-15796,-838373,63162,1545,204780294,true⟩,
 ⟨15,35,0,-15600,-831520,64639,1545,200629110,true⟩,
 ⟨15,36,0,-15367,-841310,64118,1545,202752907,true⟩,
 ⟨15,37,0,-14758,-834457,63597,1545,204395503,true⟩,
 ⟨16,35,0,-15694,-828583,64553,1545,201408645,true⟩,
 ⟨16,36,0,-15273,-829562,64032,1545,203606414,true⟩,
 ⟨17,35,0,-15788,-825646,64467,1545,202370279,true⟩,
 ⟨18,35,0,-16164,-823688,64381,1490,206710831,true⟩,
 ⟨14,40,0,-13401,-839352,62120,1545,208663527,true⟩,
 ⟨36,39,-630,-18776,-794948,61379,1545,222805467,true⟩,
 ⟨16,46,0,-12379,-841310,58822,1012,233238148,true⟩,
 ⟨31,46,-630,-14701,-805717,58162,1175,240470839,true⟩,
 ⟨92,46,-33916,-65585,-659846,86202,1175,240659439,true⟩,
 ⟨19,57,-630,-9224,-841940,53463,946,243169312,true⟩,
 ⟨131,57,-59370,-91333,-586421,102571,946,246680264,true⟩,
 ⟨25,73,-6893,-15425,-848203,50874,750,246680264,true⟩,
 ⟨31,93,-16666,-23076,-857976,49711,750,246680264,true⟩,
 ⟨15,39,0,-15796,-841310,62555,1215,216919350,true⟩]
end Aster71.Layers
end
section
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
def naG6(j g:ℕ):=200*j+1500*g
structure FrontPart19(j g:ℕ) (t:ℚ):Prop extends Frugal19 j g t where
 start:(naf4 200 1500 j g:ℚ)<t
 top:t≤((naa8*nag0 j g:ℕ):ℚ)
def na8q(j g:ℕ):Prop:=
 3≤g∧g≤3*j∧187475410<nae3 540 235 j g 0 0 0 ∧
 naG6 j g<nag0 j g
instance:Decidable (na8q j g):=by unfold na8q;infer_instance
theorem FrontPart19.valid(h:FrontPart19 j g t):na8q j g:=by
 have hb:=h.us
 have hu:=h.ux
 refine⟨hb,hu,?_,?_⟩
 · have ha:=h.toFrugal19.not_open (E:=⟨j,g,j,g⟩) ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
   exact lt_of_not_ge fun hn=>ha ⟨show 0<j by omega,show 0<g by omega,Or.inr hn⟩
 have hm:=Nat.cast_lt (α:=ℚ) |>.mp (h.start.trans_le h.top)
 exact lt_of_not_ge fun hn=>(not_le_of_gt hm) (Nat.mul_le_mul_left _ hn)
theorem FrontPart19.smallB(h:FrontPart19 j g t):j≤61:=by
 have ht:=h.valid.2.2.2
 unfold naG6 at ht
 by_cases he:g≤24
 · unfold nag0 at ht
   dsimp only at ht
   split_ifs at ht<;>omega
 exact(nag0.high ht (by omega)).1.trans (by decide)
structure Front19(D H:Finset α) (b u:α→ℕ) (m:α→ℚ) (see:α→Bool):Prop where
 prev:D.Nonempty
 sizeB: ∑i∈D,b i≤322
 sizeU: ∑i∈D,u i≤142
 defect: ∑i∈D,(u i-b i)≤81
 leading:∀i∈D,FrontPart19 (b i) (u i) (m i)
 high:∀i∈D,25≤u i→see i=true∧H.Nonempty ∧
   (D.card=1→((naa8*(200*b i+1500*u i+7000):ℕ):ℚ)≤ m i)
 caps:(∑i∈D,m i)≤((naa8*nae2 (∑i∈D,b i) (∑i∈D,u i)
  (∑i∈D,(u i-b i)):ℕ):ℚ)
 edge:H.Nonempty→(∑i∈D,b i)≤313∧(∑i∈D,u i)≤117
namespace Front19
theorem quota(p:Front19 D H b u m see)(D₀:Finset α)(h:D₀⊆D)
  (hu: ∑i∈D₀,u i≤13):
  ∑i∈D₀,m i≤((naa8*naF9 (∑i∈D₀,b i) (∑i∈D₀,u i):ℕ):ℚ):=by
 apply naF9.bound _ hu
 intro i hi
 have ha:=p.leading i (h hi)
 exact⟨ha.us,ha.ux,ha.smallB.trans (by decide),ha.extent.2.2.2,ha.start,ha.top⟩
theorem simpleWitness{s v f R:ℕ}(h:naL4 j g s v f R wide (decide (25≤g)))
  (ht:25≤g→seen=true):naL4 j g s v f R wide seen:=by
 rcases h with h|⟨hn,h⟩
 · exact Or.inl h
 exact Or.inr ⟨ht (of_decide_eq_true hn),h⟩
def point(b u:ℕ):Extent19:=⟨b,u,b,u⟩
theorem point_has(b u:ℕ):(point b u).has b u:=⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
namespace Aster71.Layers.Front19
/-- Rebuild a tariff from its speeds, two endpoint slopes and pivot.
The pivot determines the intercept and gradient by integer ceiling division. -/
def nd8x(B U b u p y z:ℕ):Glide19:=
 let s:=z%8192
 let v:=(z >>> 13)%128
 let f:=if (z >>> 20)%4=0 then 13929428529
  else if (z >>> 20)%4=1 then 7766500000 else 4364375538
 let r:=(z >>> 22)%2
 let m:=(z >>> 23)%y
 let n:=(z >>> (23+p))%y
 let J:=(z >>> (23+2*p))%68719476736
 let k:=fun x t:ℕ=>v*(120*v*(u*x+b*t)+(12*s-220*v)*u*t)
 let A:=118023*k 144503 63003*max (2890060*v) (63003*s)
 let D:=f*f*6*s*v
 let q:=2*J*D
 let xx:=4320*(1+r)
 let yy:=xx+(3-2*r)*k B U*f
 ⟨s,v,f,118023,m,n,J,(J*J*D+A*yy+q-1)/q,(A*xx*1000000000000+q-1)/q⟩
end Aster71.Layers.Front19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
def Solo(book:List Anchor19)(j g:ℕ)(t:ℚ)(wide seen:Bool):Prop:=
 ∃A∈book, ∃μ e:ℚ,A.accept j g t e (25≤g) ∧
  μ≤(A.C:ℚ)*naa8+A.tax*e∧nav1 wide seen j g j g 0 0 t μ
def singleBill(A:Anchor19)(j g:ℕ):ShiftBill19:=
 ⟨⟨A.C+A.tax*A.Q j g,0,0,0,0⟩,A.tax,0,0⟩
def flat(n:ℕ):LinearBill19:=⟨n,0,0,0,0⟩
structure Slip where
 slot:ℕ
 top:ℕ
 p:Glide19
def Slip.price(r:Slip)(book:List Anchor19):Anchor19:=
 book.getD r.slot ⟨0,0,0,0,0,0,0,0,false⟩
theorem Slip.price_mem(r:Slip)(book:List Anchor19)(h:r.slot<book.length):r.price book ∈ book:=by
 rw[price,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
 exact List.getElem_mem h
def Slip.pass(r:Slip)(book:List Anchor19)(j g a:ℕ):Prop:=
 let A:=r.price book
 let p:=r.p
 let see:=decide (25≤g)
 r.slot<book.length∧A.r≤j∧A.w≤g∧(r.top:ℤ)≤A.Q j g∧A.Q j g≤(A.E:ℤ)+a ∧
  A.η+A.Q j g≤55239+20*(j:ℤ)+1400*(g:ℤ) ∧
  A.β+A.Q j g≤264939-3051*(335-(j:ℤ)) ∧
  (A.need=true→25≤g) ∧
  naL4 j g p.s p.v p.f p.rate false see ∧
  naL4 j g p.s p.v p.f p.rate true see ∧
  (singleBill A j g).glide (point j g) (point j g) p (flat a) (flat r.top)
variable{book:List Anchor19}{r:Slip}{a c:ℕ}
instance:Decidable (r.pass book j g a):=by unfold Slip.pass;dsimp only;infer_instance
theorem Slip.sound(h:r.pass book j g a)(hj:0<j)
  (hs:25≤g→seen=true)(h₁:((naa8*a:ℕ):ℚ)≤t)
  (h₂:t≤((naa8*r.top:ℕ):ℚ)):Solo book j g t wide seen:=by
 obtain⟨hA,hj₁,hg₁,hq,hqa,hη,hβ,hn,hf,ht,hg⟩:=h
 let A:=r.price book
 have hT:naL4 j g r.p.s r.p.v r.p.f r.p.rate wide (decide (25≤g)):=by
  cases wide
  · exact hf
  exact ht
 have hlo:((flat a).eval j g j g:ℚ)≤t:=by simpa[flat,LinearBill19.eval] using h₁
 have hhi:t≤((flat r.top).eval j g j g:ℚ):=by simpa[flat,LinearBill19.eval] using h₂
 obtain⟨μ,hμ,hw⟩:=ShiftBill19.glide.sound (r:=0) (w:=0) hg (point_has _ _) (point_has _ _)
  hj le_rfl le_rfl hlo hhi (simpleWitness hT hs)
 refine⟨A,r.price_mem book hA,μ,(A.Q j g:ℚ)*naa8-t,⟨hj₁,hg₁,by linarith,hη,hβ,?_,?_,hn⟩,?_,hw⟩
 · have h₃:(r.top:ℚ)≤(A.Q j g:ℚ):=by exact_mod_cast hq
   push_cast at h₂
   linarith only[h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg naa8:(0:ℚ)≤_)]
 · have h₃:(A.Q j g:ℚ)≤A.E+(a:ℚ):=by exact_mod_cast hqa
   push_cast at h₁ ⊢
   linarith only[h₁,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg naa8:(0:ℚ)≤_)]
 · dsimp only[singleBill,LinearBill19.eval,A] at hμ ⊢
   push_cast at hμ
   linarith only[hμ]
def passList(book:List Anchor19)(j g c:ℕ):ℕ→ List Slip→Bool
 | _,[]=>false
 | a,r :: rs=>decide (r.pass book j g a) && if rs.isEmpty then decide (c≤r.top)
  else passList book j g c r.top rs
theorem listSound{rs:List Slip}(h:passList book j g c a rs=true)(hj:0<j)
  (hs:25≤g→seen=true)(h₁:((naa8*a:ℕ):ℚ)≤t)
  (h₂:t≤((naa8*c:ℕ):ℚ)):Solo book j g t wide seen:=by
 induction rs generalizing a with
 | nil=>simp[passList] at h
 | cons e es ih=>
  rw[passList,Bool.and_eq_true] at h
  by_cases he:t≤((naa8*e.top:ℕ):ℚ)
  · exact Slip.sound (of_decide_eq_true h.1) hj hs h₁ he
  have hn:=h.2
  split at hn
  · have hv:c≤e.top:=of_decide_eq_true hn
    exact False.elim (he (h₂.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hv))))
  exact ih hn (le_of_not_ge he)
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
variable{book:List Anchor19}{xs:List Slip}{xs₀:List (List Slip)}
def floor(j g:ℕ):=naG6 j g+if 25≤g then 7000 else 0
def limit(j g:ℕ):=min (nag0 j g) (nae2 j g (g-j))
def cell(book:List Anchor19)(j g:ℕ)(xs:List Slip):Bool:=
 if na8q j g then passList book j g (limit j g) (floor j g) xs else true
def Cells(book:List Anchor19)(j g:ℕ):Prop:=
 ∀{t:ℚ} {wide seen:Bool},FrontPart19 j g t →
  (25≤g→seen=true) →
  ((naa8*floor j g:ℕ):ℚ)≤t →
  t≤((naa8*nae2 j g (g-j):ℕ):ℚ) →
  Solo book j g t wide seen
theorem cellSound(h:cell book j g xs=true):Cells book j g:=by
 intro t wide seen hp hs h₁ h₂
 rw[cell,if_pos hp.valid] at h
 have hj:=hp.us
 have hg:=hp.ux
 apply listSound h (by omega) hs h₁
 unfold limit
 rcases le_total (nag0 j g) (nae2 j g (g-j)) with h|h
 · rw[min_eq_left h]
   exact hp.top
 rw[min_eq_right h]
 exact h₂
def audit(book:List Anchor19)(g:ℕ):ℕ→ List (List Slip)→Bool
 | j,[]=>decide (61<j)
 | j,x::xs=>cell book j g x && audit book g (j+1) xs
def Row(book:List Anchor19)(g:ℕ):= ∀j,j≤61→1≤j→ Cells book j g
theorem auditSound(h:audit book g i xs₀=true):
  ∀j,j≤61→i≤j→ Cells book j g:=by
 induction xs₀ generalizing i with
 | nil=>
  simp only[audit,decide_eq_true_eq] at h
  intro j h₀ h₁
  omega
 | cons x xs ih=>
  rw[audit,Bool.and_eq_true] at h
  intro j h₀ h₁
  rcases h₁.eq_or_lt with rfl|hlt
  · exact cellSound h.1
  exact ih h.2 j h₀ hlt
theorem one(p:Front19 D H b u m see)(h:D.card=1)(wide:Bool)
  (cert:∀g,3≤g→ g≤37→Row book g):
  ∃A∈book,A.covers wide D H b u m see:=by
 obtain⟨r,rfl⟩:=card_eq_one.mp h
 have st:=p.leading r (mem_singleton_self _)
 have he:=p.high r (mem_singleton_self _)
 have hh:=st.us
 have ht:=st.ux
 have h₁:((naa8*floor (b r) (u r):ℕ):ℚ)≤ m r:=by
  unfold floor
  by_cases hu:25≤u r
  · rw[if_pos hu]
    exact(he hu).2.2 h
  rw[if_neg hu,Nat.add_zero]
  exact st.start.le
 have h₂:=p.caps
 simp only[sum_singleton] at h₂
 obtain⟨A,ha,μ,e,hc,hμ,hf⟩:=
  cert (u r) hh st.extent.2.2.2 (b r) st.smallB (by omega)
   (wide:=wide) (seen:=see r) st (fun h=>(he h).1) h₁ h₂
 refine⟨A,ha,fun _=>μ,e,?_⟩
 simp only[sum_singleton,mem_singleton,forall_eq]
 exact⟨⟨hc.small,hc.few,hc.first,hc.second,hc.third,hc.bottom,hc.top,
  fun hh=>(he (hc.gate hh)).2.1⟩,hμ,hf⟩
end Front19
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers
variable{h k c z d f n m μ t:ℕ}
/-- For an integral order other than one, the first possible value is two. -/
private theorem nkS1{A B C D T:ℚ}
  (hc:0≤C)(hd:0<D)(ht:0≤T)
  (slope:A*D≤(C+4*D)*T)
  (drop:A*(C+2*D)≤2*T*(C+2*D)+B*D)
  (e:ℕ)(he:1≤e):
  ((e:ℚ)-1)*A+B*(C+D)/(C+e*D)≤B+((e:ℚ)-1)*e*T:=by
 rcases eq_or_ne e 1 with rfl|hne
 · simp[mul_div_cancel_right₀ B (show C+D≠0 from (by positivity:0<C+D).ne')]
 have he':(2:ℚ)≤e:=by exact_mod_cast (show 2≤e by omega)
 have step:A*(C+e*D)≤(e:ℚ)*T*(C+e*D)+B*D:=by
  linarith only[drop,mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr slope),
   mul_nonneg (sq_nonneg ((e:ℚ)-2)) (mul_nonneg ht hd.le)]
 have hr:=mul_le_mul_of_nonneg_left step (show 0≤(e:ℚ)-1 by linarith only[he'])
 rw[←le_sub_iff_add_le',div_le_iff₀ (show 0<C+(e:ℚ)*D by positivity)]
 linarith only[hr]
def na6D(h k c z d f n μ t:ℕ):Prop:=
 let b:=base19 h k c z d f n
 let p:=premI h z (k+c) n
 let y:=d*t/f
 0<h∧0<k∧0<d∧0<f∧b+2+k*t≤μ ∧
  (premiumOK b p y (c*f+d) d ∨
   p*d≤(c*f+4*d)*y∧p*(c*f+2*d)≤2*y*(c*f+2*d)+b*d)
instance:Decidable (na6D h k c z d f n μ t):=by
 unfold na6D;dsimp only;infer_instance
theorem na6D.sound(h₀:na6D h k c z d f n μ t)(m:ℕ):
  Chord19 h k c z ((d:ℚ)/f) n m k μ t:=by
 obtain⟨hh,hk,hd,hf,ha,hp|⟨hs,hq⟩⟩:=h₀
 · exact naY8.sound ⟨hh,hk,hd,hf,ha,hp⟩ m
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have hp:=premI_ok hh (show 0<k+c by omega) z n
 rw[add_ratio hf,Nat.cast_add] at hb
 rw[Nat.cast_add] at hp
 have hr:0<(d:ℚ)/f:=by positivity
 have ht:(↑(d*t/f:ℕ):ℚ)≤((d:ℚ)/f)*t:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℚ)<f)]
  exact_mod_cast (Nat.div_mul_le_self (d*t) f)
 let A:=premium h z ((k:ℚ)+c) n
 let B:=basic h z ((k:ℚ)+c) ((c:ℚ)+d/f) n
 let y:=(↑(d*t/f:ℕ):ℚ)
 have slope:A*((d:ℚ)/f)≤(c+4*((d:ℚ)/f))*y:=by
  refine(mul_le_mul_of_nonneg_right hp hr.le).trans ?_
  have he:(premI h z (k+c) n:ℚ)*d≤(c*(f:ℚ)+4*d)*y:=by
   unfold y
   exact_mod_cast hs
  field_simp
  linarith only[he]
 have drop:A*(c+2*((d:ℚ)/f))≤2*y*(c+2*((d:ℚ)/f))+B*((d:ℚ)/f):=by
  apply(mul_le_mul_of_nonneg_right hp (show 0≤(c:ℚ)+2*((d:ℚ)/f) by positivity)).trans
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hb.1 hr.le))
  unfold base19 at hq
  have he:(premI h z (k+c) n:ℚ)*(c*(f:ℚ)+2*d) ≤
    2*y*(c*(f:ℚ)+2*d)+(centerI h z (k+c) f (c*f+d) n:ℚ)*d:=by
   unfold y
   exact_mod_cast hq
  field_simp
  linarith only[he]
 refine⟨Nat.cast_pos.mpr hh,hr,B,⟨(Nat.cast_nonneg _).trans ht,?_⟩,?_⟩
 · intro e he _
   have he':(1:ℚ)≤e:=by exact_mod_cast he
   have hg:=bill_centered he (Nat.cast_nonneg c) hr (show(0:ℚ)<h by positivity)
    (show(0:ℚ)<(k:ℚ)+c by positivity) z n
   exact hg.trans ((nkS1 (Nat.cast_nonneg c) hr (Nat.cast_nonneg _)
    slope drop e he).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht
     (mul_nonneg (sub_nonneg.mpr he') (Nat.cast_nonneg _)))))
 · unfold base19 at ha
   have hq:(↑(centerI h z (k+c) f (c*f+d) n):ℚ)+2+k*t≤μ:=by exact_mod_cast ha
   unfold B
   linarith only[hq,hb.2]
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure Mesh19 where
 j:ℤ
 g:ℤ
 o:ℤ
 jr:ℤ
 gr:ℤ
 ro:ℤ
 jw:ℤ
 gw:ℤ
 wo:ℤ
def Mesh19.cost(M:Mesh19)(j g h B U:ℕ):ℤ:=
 (M.j+M.jr*B+M.jw*U)*j+(M.g+M.gr*B+M.gw*U)*g +
 (M.o+M.ro*B+M.wo*U)*h
structure MeshFee19 where
 coeff:Mesh19
 mark:ℕ
 ν:ℕ
def MeshFee19.eval(F:MeshFee19)(j g B U:ℕ):ℤ:=
 naa8*(F.coeff.cost j g F.mark B U+(F.ν:ℤ)*(200*j+1500*g))
namespace MeshFee19
variable{a b c d j g B U:ℕ}{x y:ℚ}
theorem row(F:MeshFee19)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  (F.eval j g B U:ℚ)=x*F.eval a b B U+y*F.eval c d B U:=by
 unfold eval Mesh19.cost
 push_cast
 rw[ha,hb]
 linear_combination -((naa8:ℚ)*(F.coeff.o+F.coeff.ro*(B:ℚ)+F.coeff.wo*(U:ℚ))*F.mark)*hs
theorem col(F:MeshFee19)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  (F.eval j g B U:ℚ)=x*F.eval j g a b+y*F.eval j g c d:=by
 unfold eval Mesh19.cost
 push_cast
 rw[ha,hb]
 linear_combination -((naa8:ℚ)*(F.coeff.j*(j:ℚ)+F.coeff.g*(g:ℚ)+
  F.coeff.o*F.mark+F.ν*(200*(j:ℚ)+1500*(g:ℚ))))*hs
end MeshFee19
structure MeshBill19 where
 fee:MeshFee19
 tax:ℕ
 r:ℕ
 w:ℕ
namespace MeshBill19
open ShiftBill19 (line assures of_nat nbh9)
def net(G:MeshBill19)(j g B U:ℕ)(z:ℚ):=
 (G.fee.eval j g B U:ℚ)-G.tax*(z+1)
open OnePlan19
structure Node(G:MeshBill19) (V:Extent19) (p:Glide19) (l:ℕ)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 chord:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U) (nad6 p.v j g p.s G.r G.w)
  (nad6 p.v j g p.s 144503 63003+line p.base p.grad z) ((720/p.f)*z)
  (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U z) l
variable{G:MeshBill19}{R:LinearBill19}{V:Extent19}{p:Glide19}{l:ℕ}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem Node.mix{A C D F:ℕ}(h:Node G V p l a b A C z₁)(h':Node G V p l c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hf:(G.fee.eval j g B U:ℚ)=x*G.fee.eval a b A C+y*G.fee.eval c d D F)
  (hM:nad6 p.v j g p.s B U=x*nad6 p.v a b p.s A C+y*nad6 p.v c d p.s D F):
  Node G V p l j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 refine h.chord.mix h'.chord hx hy hs ?_ hM ?_ ?_ ?_ hM ?_
 · unfold naE2
   dsimp only
   rw[ha,hb]
   ring
 · unfold nad6
   dsimp only
   rw[ha,hb]
   ring
 · unfold nad6
   dsimp only
   rw[ha,hb]
   unfold line
   rw[he]
   linear_combination aux p.base
 · rw[he]
   ring
 apply le_of_eq
 unfold net
 rw[he,hf]
 linear_combination -(G.tax:ℚ)*hs
theorem Node.axis(h:Node G V p l a b B U (R.eval a b B U))
  (h':Node G V p l c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) (G.fee.row hs ha hb) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
theorem Node.other(h:Node G V p l j g a b (R.eval j g a b))
  (h':Node G V p l j g c d (R.eval j g c d))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) (G.fee.col hs ha hb) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
def imprint(G:MeshBill19)(V:Extent19)(p:Glide19)(l:ℕ)
  (R:LinearBill19)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=netM18 p.v j g p.s B U
 let z:=netM18 p.v j g p.s 144503 63003+(p.base+p.grad*(n.toNat/naa8))
 let h:=netH18 p.v j g p.s
 0<n∧n.toNat/naa8*naa8=n.toNat∧0≤a ∧
  na6D h k (netM18 p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat l
variable{G:MeshBill19}{p:Glide19}{l:ℕ}{R:LinearBill19}{E V:Extent19}
 {j g B U:ℕ}{wide:Bool}{Q:Reach19}
instance:Decidable (G.imprint V p l R j g B U):=by unfold imprint;dsimp only;infer_instance
theorem imprint.sound(h:G.imprint V p l R j g B U)(hs:33*p.v≤p.s):
  G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,naX1 hs,nag6 hs,nag6 hs,nag6 hs] at hi
 have eq:(((R.eval j g B U).toNat/naa8:ℕ):ℚ)=((R.eval j g B U):ℚ)/naa8:=by
  rw[eq_div_iff (show(naa8:ℚ)≠0 by norm_num[naa8]),←Nat.cast_mul,hr,of_nat hl.le]
 refine⟨Int.cast_pos.mpr hl,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,eq,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hi
 exact hi
def corners(G:MeshBill19)(E V:Extent19)(p:Glide19)(l:ℕ)(R:LinearBill19):Prop:=
 OnePlan19.vertices E (fun j g=>OnePlan19.vertices V (fun B U=>G.imprint V p l R j g B U))
instance:Decidable (G.corners E V p l R):=by unfold corners;infer_instance
theorem corners.sound(h:G.corners E V p l R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.imprint V p l R a b B U)):
   G.Node V p l a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.Node V p l a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>Node.other ha hb) hv
 have hd:vertices E (fun j g=>G.Node V p l j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>Node.axis ha hb) he
variable{G:MeshBill19}{V E:Extent19}{j g B U r w:ℕ}
 {R S:LinearBill19}{p:Glide19}{m:ℚ}{see wide:Bool}
def glide(G:MeshBill19)(E V:Extent19)(p:Glide19)(R S:LinearBill19):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  assures p.pivot p.base p.grad (p.rate*y*a) k p.f q∧p.last≤p.slope ∧
  G.corners E V p p.slope R∧G.corners E V p p.last S
instance:Decidable (G.glide E V p R S):=by unfold glide;dsimp only;infer_instance
theorem glide.sound(h:G.glide E V p R S)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hb₀:G.r≤r)(hu₀:G.w≤w)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hhi:m≤(S.eval j g B U:ℚ))
  (hT:naL4 j g p.s p.v p.f p.rate wide see):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧nav1 wide see j g B U r w m μ:=by
 let n:= ⌊m⌋₊
 let l:=R.eval j g B U
 let u:=S.eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hd₁:=(h.2.2.2.2.2.2.2.1).sound he hv' h.2.1
 have hd₂:=(h.2.2.2.2.2.2.2.2).sound he hv' h.2.1
 have hnm:(n:ℚ)≤ m:=Nat.floor_le (hd₁.pos.le.trans hlo)
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=na0H (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 have h₀:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U)
   (nad6 p.v j g p.s G.r G.w)
   (nad6 p.v j g p.s 144503 63003+line p.base p.grad n) ((720/p.f)*n)
   (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U n)
   (x*p.slope+y*p.last):=by
  refine hd₁.chord.between hd₂.chord hx hy hadd ?_ ?_ ?_ ?_ (Nat.cast_le.mpr h.2.2.2.2.2.2.1)
  · unfold line
    rw[hnc]
    dsimp only[l,u]
    linear_combination -(nad6 p.v j g p.s 144503 63003+p.base)*hadd
  · rw[hnc]
    dsimp only[l,u]
    ring
  · unfold net
    rw[hnc]
    dsimp only[l,u]
    linear_combination ((G.fee.eval j g B U:ℚ)-G.tax)*hadd
  exact mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity)
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp (show(0:ℚ)<n from hd₁.pos.trans_le
  (by rw[←of_nat hlpos];exact Nat.cast_le.mpr (Nat.le_floor hh₁)))
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,line p.base p.grad n,hnm,hT,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(G.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=h₀.forward (nad6.grow hs le_rfl le_rfl hb₀ hu₀) le_rfl
  (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · have heps:(0:ℚ)<line p.base p.grad n:=by unfold line;positivity
   refine⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply nbh9 hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   have hv₁:=hm.sound n
   rw[Nat.cast_mul,Nat.cast_mul] at hv₁
   refine le_trans ?_ hv₁
   gcongr
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq]
 intro J
 exact hc.valid
end MeshBill19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
def thru(f:ℕ→Bool):ℕ→Bool
 | 0=>f 0
 | n+1=>f (n+1) && thru f n
theorem thru_at{f:ℕ→Bool}{i n:ℕ}(h:thru f n=true)
  (hi:i≤n):f i=true:=by
 induction n with
 | zero=>simpa[show i=0 by omega] using (show f 0=true from h)
 | succ n ih=>
  rw[thru,Bool.and_eq_true] at h
  rcases hi.eq_or_lt with h'|h'
  · exact h' ▸ h.1
  exact ih h.2 (by omega)
def cropRow(z:ℕ):ℕ:=
 if z=6 then 83644112537617472576931274370538229847522973143390276545103865546298129780614449619908694806225344238525435628489265437392649148978254047571622099422252197252276682752 else
 if z=7 then 1609240145320642170354419294706449085309377087404652554834295335871638949991836036971391932083364385513431021106626932100127074034710907833274644856423943389587603016921711104409731072 else
 if z=8 then 34011847065900532286748407291643490647972278155314488127476118740834997122580819017117007911495262675152697460969731858629726112707705341398617779233400438370068358440508486625968580930539339886100480 else
 if z=9 then 238026596324276029138203879793466108102352727660229007846735917694179982304890897424981498619821983943078222047647545872533654511049798755211491112861063872539017335221824830481121354227007076100828407757662454115947498557429808080075951767648468992 else
 if z=10 then 4482252092985886395406435267392845383439738590775040165745938029656737232381237010687338158684677464117089503003707750673807146080886735023612573315369462992427504246109738180469549055259838960762277819344172134668647454536016056173103337529094953018353964076236800 else
 if z=11 then 90273171589827763941092424663073336395557297267999107121155765466042700216119149636069797735849037415128268098486169618075002869787045063027628341116301571759696937136819806176728008409595472501498010791447803001637549014901546119785288409588185732563426617785179713441469061660672 else
 if z=12 then 602092285261388314479818765506500033419059966816635638295704607329838453325852235523488461087864915016665772652743444026782988342520860085668369176233065997371660220811548324025745583977462031975010118967763713028317888996541134280224792570669656253257073156762555255199870664621105329461337851045842648201737756574020010856415232 else
 if z=13 then 11215031716682231296757406614500586437500108913659979243065593682922342925147583851109533949304137750008638471866856873582488432207627172830299325198225005014846242637590163427337370882195851825751382673481146208712183383879657502452865492596935227081049849184786451484509658337064128131503712006575501715028650289816656464868908807089394192220160 else
 0
def cropCost(r z:ℕ):ℕ:=(cropRow z >>> (18*r))%262144
def cutRow(g:ℕ):Bool:=thru (fun j=>
 if naG6 j g<nag0 j g then
  thru (fun z=>if 3≤z then thru (fun r=>
   decide (0<naF9 r z→nag0 j g+naF9 r z ≤
    cropCost (j+r) (g+z))) (5*z) else true) (13-g)
 else true) 61
def attrRow(g:ℕ):Bool:=thru (fun j=>
 if 0<j∧g≤3*j∧naG6 j g<nag0 j g then
  decide (2≤j∧j≤5*g∧(4≤j∨5≤g))
 else true) 61
theorem cutRows(g:ℕ)(h:3≤g)(h₁:g≤10):cutRow g=true:=by
 interval_cases g<;>decide+kernel
theorem cropBound{r z:ℕ}(hv:na8q j g)(hj:j≤61)
  (hz:3≤z)(hr:r≤5*z)(h₁:g+z≤13)(hc:0<naF9 r z):
  nag0 j g+naF9 r z≤cropCost (j+r) (g+z):=by
 have hv':=hv.1
 have h:=cutRows g hv' (by omega)
 unfold cutRow at h
 have q:=thru_at h hj
 rw[if_pos hv.2.2.2] at q
 have q':=thru_at q (show z≤13-g by omega)
 rw[if_pos hz] at q'
 exact(of_decide_eq_true (thru_at q' hr)) hc
theorem attrs:thru (fun g=>if 3≤g then attrRow g else true) 37=true:=by decide+kernel
theorem attrs_at(h:FrontPart19 j g t):2≤j∧j≤5*g∧(4≤j∨5≤g):=by
 have hv:=h.valid
 have ha:g≤37:=h.extent.2.2.2
 have h₁:=thru_at attrs ha
 rw[if_pos hv.1] at h₁
 unfold attrRow at h₁
 have h₂:=thru_at h₁ h.smallB
 have h₃:=hv.1
 have h₄:=hv.2.1
 rw[if_pos (show 0<j∧g≤3*j∧naG6 j g<nag0 j g
   from ⟨by omega,h₄,hv.2.2.2⟩)] at h₂
 exact of_decide_eq_true h₂
theorem dims(p:Front19 D H b u m see){L:Finset α}(hl:L⊆D)(hn:L.Nonempty):
  2≤ ∑i∈L,b i∧3≤ ∑i∈L,u i∧(∑i∈L,u i)≤3*∑i∈L,b i ∧
  (∑i∈L,b i)≤5*∑i∈L,u i∧(4≤ ∑i∈L,b i∨5≤ ∑i∈L,u i):=by
 obtain⟨a,ha⟩:=hn
 have hb:=single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) ha
 have hu:=single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) ha
 have h₁:=p.leading a (hl ha)
 have h₂:=attrs_at h₁
 refine⟨h₂.1.trans hb,h₁.us.trans hu,?_,?_,h₂.2.2.imp (fun t=>t.trans hb) (fun t=>t.trans hu)⟩
 · rw[mul_sum]
   exact sum_le_sum fun i hi=>(p.leading i (hl hi)).ux
 · rw[mul_sum]
   exact sum_le_sum fun i hi=>(attrs_at (p.leading i (hl hi))).2.1
theorem startSum(p:Front19 D H b u m see){L:Finset α}
  (hl:L⊆D)(hn:L.Nonempty):
  ((naa8*naG6 (∑i∈L,b i) (∑i∈L,u i):ℕ):ℚ) < ∑i∈L,m i:=by
 have h: ∑i∈L,((naf4 200 1500 (b i) (u i):ℕ):ℚ) < ∑i∈L,m i:=
  sum_lt_sum_of_nonempty hn fun i hi=>(p.leading i (hl hi)).start
 simpa only[naf4,naG6,mul_sum,←sum_add_distrib,Nat.cast_sum] using h
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
variable{r z:ℕ}
def Rest(j g B U:ℕ)(k:Bool):Prop:=
 j+2≤B∧g+3≤U∧U+3*j≤3*B+g∧B+5*g≤5*U+j ∧
 (j+4≤B∨g+5≤U)∧(k=false→ g<25)∧(k=true→ g<25→j+9≤B∧g+25≤U) ∧
 (U-g≤13→0<naF9 (B-j) (U-g))
def Piece(j g B U:ℕ)(k:Bool):Prop:=
 na8q j g∧j≤61∧g≤37∧Rest j g B U k
def amount(B U:ℕ):=if U≤13 then min (nae2 B U 81) (cropCost B U)
 else nae2 B U 81
def Site(B U:ℕ)(k:Bool):Prop:=
 4≤B∧6≤U∧B≤322∧U≤142∧B≤5*U∧U≤3*B∧U≤B+81 ∧
 (k=true→11≤B∧28≤U∧B≤313∧U≤117)∧naG6 B U<amount B U
variable{k:Bool}{a:α} [DecidableEq α]
def Flag(D:Finset α)(u:α→ℕ)(k:Bool):Prop:=
 k=true↔ ∃i∈D,25≤u i
theorem remove_info(p:Front19 D H b u m see)(hh:2≤D.card)(ha:a∈D):
  let L:=D.erase a
  (∑i∈D,b i)=b a + ∑i∈L,b i ∧
  (∑i∈D,u i)=u a + ∑i∈L,u i ∧
  (∑i∈D,m i)=m a + ∑i∈L,m i∧L.Nonempty ∧
  ((∑i∈L,u i)≤13→0<naF9 (∑i∈L,b i) (∑i∈L,u i)):=by
 classical
 have hn:(D.erase a).Nonempty:=card_pos.mp (by rw[card_erase_of_mem ha];omega)
 refine⟨(add_sum_erase _ b ha).symm,(add_sum_erase _ u ha).symm,(add_sum_erase _ m ha).symm,hn,?_⟩
 intro hs
 have h₁:=p.startSum (erase_subset a D) hn
 have h₂:=p.quota _ (erase_subset a D) hs
 have h₃:=Nat.cast_lt (α:=ℚ) |>.mp (h₁.trans_le h₂)
 by_contra! h
 rw[Nat.eq_zero_of_le_zero h,Nat.mul_zero] at h₃
 omega
theorem stock(p:Front19 D H b u m see)(hh:2≤D.card)(hk:Flag D u k)
  (a:α)(ha:a∈D):
  Piece (b a) (u a) (∑i∈D,b i) (∑i∈D,u i) k:=by
 classical
 obtain⟨hr,hz,_,hn,hg⟩:=p.remove_info hh ha
 have h:=p.leading a ha
 obtain⟨hb,hu,h₁,h₂,h₃⟩:=p.dims (erase_subset a D) hn
 refine⟨h.valid,h.smallB,h.extent.2.2.2,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
 · intro he
   exact lt_of_not_ge fun ht=>Bool.false_ne_true (he.symm.trans (hk.mpr ⟨a,ha,ht⟩))
 · intro ht hlow
   obtain⟨x,hx,hux⟩:=hk.mp ht
   have hxl:x∈D.erase a:=mem_erase.mpr ⟨by rintro rfl;omega,hx⟩
   have hl:=single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) hxl
   have hl':=single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) hxl
   have hv:=(p.leading x hx).ux
   omega
 · intro tt
   rw[hr,hz,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
   exact hg (by omega)
theorem budget(p:Front19 D H b u m see)(hh:2≤D.card):
  ∑i∈D,m i≤((naa8*amount (∑i∈D,b i) (∑i∈D,u i):ℕ):ℚ):=by
 have h₀:=p.caps.trans (Nat.cast_le (α:=ℚ) |>.mpr
  (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl p.defect)))
 unfold amount
 split
 case isFalse=>exact h₀
 rename_i hu
 rcases le_total (nae2 (∑i∈D,b i) (∑i∈D,u i) 81) (cropCost (∑i∈D,b i) (∑i∈D,u i)) with hmin|hmin
 · rw[min_eq_left hmin];exact h₀
 rw[min_eq_right hmin]
 obtain⟨a,ha⟩:=p.prev
 obtain⟨hr,hz,hm,hn,hg⟩:=p.remove_info hh ha
 have h:=p.leading a ha
 have hd:=p.dims (erase_subset a D) hn
 have hu':(∑i∈D.erase a,u i)≤13:=by omega
 rw[hm,hr,hz]
 refine(add_le_add h.top (p.quota _ (erase_subset a D) hu')).trans ?_
 rw[←Nat.cast_add,←Nat.mul_add]
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (cropBound h.valid h.smallB hd.2.1 hd.2.2.2.1
  (by omega) (hg hu')))
theorem site(p:Front19 D H b u m see)(hh:2≤D.card)(hk:Flag D u k):
  Site (∑i∈D,b i) (∑i∈D,u i) k:=by
 obtain⟨a,ha⟩:=p.prev
 obtain⟨hr,hz,_⟩:=p.remove_info hh ha
 have h:=p.stock hh hk a ha
 have h₁:=attrs_at (p.leading a ha)
 have h₂:=h.1.1
 have hd:=p.dims (show D⊆D from Subset.rfl) p.prev
 have hb:=h.2.2.2.1
 have hu:=h.2.2.2.2.1
 refine⟨by omega,by omega,p.sizeB,p.sizeU,hd.2.2.2.1,hd.2.2.1,?_,?_,?_⟩
 · calc
    _≤ ∑i∈D,(b i+(u i-b i)):=sum_le_sum fun i _=>by omega
    _≤_:=by rw[sum_add_distrib];exact Nat.add_le_add_left p.defect _
 · intro hi
   obtain⟨x,hx,hu'⟩:=hk.mp hi
   have hs:=(p.stock hh hk x hx).2.2.2
   have h₃:=hs.1
   have h₄:=hs.2.1
   have h₅:=(p.leading x hx).ux
   exact⟨by omega,by omega,p.edge (p.high x hx hu').2.1⟩
 exact Nat.lt_of_mul_lt_mul_left
  (Nat.cast_lt (α:=ℚ) |>.mp ((p.startSum (show D⊆D from Subset.rfl) p.prev).trans_le (p.budget hh)))
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
def flagU(g:ℕ):=if 25≤g then 1 else 0
def flagK(k:Bool):=if k=true then 1 else 0
structure Crown where
 pane:Extent19
 price:Anchor19
 coeff:Mesh19
 tax:ℕ
 hot:Bool
namespace Crown
variable{c:Crown}
def bill(c:Crown)(h:ℕ):MeshBill19:=⟨⟨c.coeff,h,c.tax⟩,c.tax,0,0⟩
def good(c:Crown)(B U:ℕ):Prop:=
 let A:=c.price
 let q:=A.Q B U
 let f:=c.coeff
 A.r≤B∧A.w≤U∧(amount B U:ℤ)≤q∧q≤(A.E:ℤ)+naG6 B U ∧
 A.η+q≤55239+20*(B:ℤ)+1400*(U:ℤ)∧A.β+q≤264939-3051*(335-(B:ℤ)) ∧
 (A.need=true→c.hot=true)∧c.tax≤A.tax∧f.o+f.ro*B+f.wo*U≤0 ∧
 f.cost B U (flagK c.hot) B U≤A.C+c.tax*(q-(naG6 B U:ℤ))
instance:Decidable (c.good B U):=by unfold good;dsimp only;infer_instance
def Claim(c:Crown)(j g B U:ℕ):=
 ∀{t:ℚ} {wide seen:Bool},FrontPart19 j g t→(25≤g→seen=true) →
  ∃ξ:ℚ,ξ+c.tax*t≤(c.bill (flagU g)).fee.eval j g B U ∧
   nav1 wide seen j g B U 0 0 t ξ
def Pay(c:Crown)(B U:ℕ):=
 ∀j g:ℕ,Piece j g B U c.hot→c.Claim j g B U
theorem marked(hk:Flag D u c.hot):flagK c.hot≤ ∑i∈D,flagU (u i):=by
 unfold flagK
 split
 next h=>
  obtain⟨a,ha,hg⟩:=hk.mp h
  exact le_trans (by simp[flagU,hg]) (single_le_sum (f:=fun i=>flagU (u i)) (fun _ _=>Nat.zero_le _) ha)
 exact Nat.zero_le _
theorem salary(hk:Flag D u c.hot)(hc:c.good B U)
  (hb:B=∑i∈D,b i)(hu:U=∑i∈D,u i):
  (∑i∈D,((c.bill (flagU (u i))).fee.eval (b i) (u i) B U:ℚ)) ≤
   (naa8:ℚ)*((c.price.C:ℚ)+c.tax*(c.price.Q B U:ℚ)):=by
 obtain⟨_,_,_,_,_,_,_,_,h₁,h₂⟩:=hc
 have hp:=mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr (marked hk)) h₁
 have he:(∑i∈D,(c.bill (flagU (u i))).fee.eval (b i) (u i) B U) =
   (naa8:ℤ)*(c.coeff.cost B U (∑i∈D,flagU (u i)) B U +
    c.tax*(naG6 B U:ℤ)):=by
  simp only[bill,MeshFee19.eval,Mesh19.cost,naG6,Finset.sum_add_distrib,
   ←Finset.mul_sum,←Nat.cast_sum,←hb,←hu,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 have h':(∑i∈D,(c.bill (flagU (u i))).fee.eval (b i) (u i) B U) ≤
   (naa8:ℤ)*(c.price.C+c.tax*c.price.Q B U):=by
  rw[he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Mesh19.cost at h₂ ⊢
  linarith only[h₂,hp]
 exact_mod_cast h'
theorem ground[DecidableEq α](p:Front19 D H b u m see)(hh:2≤D.card)
  (hk:Flag D u c.hot)(hc:c.good B U)
  (hb:B=∑i∈D,b i)(hu:U=∑i∈D,u i):
  c.price.accept B U (∑i∈D,m i)
   ((c.price.Q B U:ℚ)*naa8-∑i∈D,m i) H.Nonempty:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩:=hc
 refine⟨h₁,h₂,by linarith,h₅,h₆,?_,?_,?_⟩
 · have hq:(amount B U:ℚ)≤(c.price.Q B U:ℚ):=by exact_mod_cast h₃
   have h:=p.budget hh
   rw[←hb,←hu,Nat.cast_mul] at h
   linarith only[h,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg naa8)]
 · have hq:(c.price.Q B U:ℚ)≤c.price.E+(naG6 B U:ℚ):=by exact_mod_cast h₄
   have h:=p.startSum (show D⊆D from Subset.rfl) p.prev
   rw[←hb,←hu,Nat.cast_mul] at h
   rw[Nat.cast_mul]
   linarith only[h,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg naa8)]
 intro hs
 obtain⟨a,ha,ht⟩:=hk.mp (h₇ hs)
 exact(p.high a ha ht).2.1
theorem use[DecidableEq α](p:Front19 D H b u m see)(hh:2≤D.card)
  (hk:Flag D u c.hot)(hc:c.good B U)
  (hb:B=∑i∈D,b i)(hu:U=∑i∈D,u i)(hp:c.Pay B U)
  (wide:Bool):c.price.covers wide D H b u m see:=by
 classical
 have hx (a:α):∃ξ:ℚ,a∈D →
   ξ+c.tax*m a≤(c.bill (flagU (u a))).fee.eval (b a) (u a) B U ∧
    nav1 wide (see a) (b a) (u a) B U 0 0 (m a) ξ:=by
  by_cases ha:a∈D
  · have h:=p.stock hh hk a ha
    rw[←hb,←hu] at h
    obtain⟨x,hr⟩:=hp _ _ h (t:=m a) (wide:=wide) (seen:=see a)
     (p.leading a ha) (fun hg=>(p.high a ha hg).1)
    exact⟨x,fun _=>hr⟩
  exact⟨0,fun a=>False.elim (ha a)⟩
 choose ξ hξ using hx
 have ht:=ground p hh hk hc hb hu
 have hs:=(sum_le_sum fun i hi=>(hξ i hi).1).trans (salary hk hc hb hu)
 rw[sum_add_distrib,←mul_sum] at hs
 have hb':c.tax≤c.price.tax:=hc.2.2.2.2.2.2.2.1
 have hle:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hb') ht.bottom
 unfold Anchor19.covers
 dsimp only
 rw[←hb,←hu]
 exact⟨ξ,_,ht,by linarith only[hs,hle],fun a ha=>(hξ a ha).2⟩
end Crown
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
variable{c:Crown}{E V:Extent19}{k:Bool}{d:ℕ}{h:Glide19}
def viable(V:Extent19)(k:Bool)(j g:ℕ):Prop:=
 j+2≤V.b1∧g+3≤V.u1 ∧
 V.u0+3*j≤3*V.b1+g∧V.b0+5*g≤5*V.u1+j ∧
 (j+4≤V.b1∨g+5≤V.u1) ∧
 (k=false→ g<25)∧(k=true→ g<25→j+9≤V.b1∧g+25≤V.u1) ∧
 (V.b0=V.b1→V.u0=V.u1→V.u1-g≤13→0<naF9 (V.b1-j) (V.u1-g))∧na8q j g
instance:Decidable (viable V k j g):=by unfold viable;infer_instance
theorem Piece.viable_at(h₀:Piece j g B U k)(hv:V.has B U):viable V k j g:=by
 obtain⟨hj,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h₀
 obtain⟨hb,hr,hu,ht⟩:=hv
 refine⟨by omega,by omega,by omega,by omega,by omega,h₆,fun hk hg=> ?_,?_,hj⟩
 · have:=h₇ hk hg
   omega
 · intro h h'
   rwa[show V.b1=B by omega,show V.u1=U by omega]
def lo(d:ℕ):LinearBill19:=⟨d,200,1500,0,0⟩
def onLeaf(E:Extent19)(d:ℕ)(h:Glide19)(j g:ℕ):Prop:=
 E.has j g∧flagU g=flagU E.u0∧nag0 j g≤d+naG6 j g ∧
 naL4 j g h.s h.v h.f h.rate false (decide (25≤g)) ∧
 naL4 j g h.s h.v h.f h.rate true (decide (25≤g))
instance:Decidable (onLeaf E d h j g):=by unfold onLeaf Extent19.has;infer_instance
def valid(c:Crown)(E:Extent19)(d:ℕ)(h:Glide19):=
 (c.bill (flagU E.u0)).glide E c.pane h (lo 0) (lo d)
instance:Decidable (valid c E d h):=by unfold valid;infer_instance
theorem lo_eval(j g d:ℕ):(lo d).eval j g B U =
  (↑(naa8*(d+naG6 j g):ℕ):ℤ):=by
 unfold lo naG6 LinearBill19.eval
 push_cast
 ring
theorem onLeaf.sound(hv:c.pane.has B U)(hpos:0<c.pane.b0)
  (hp:valid c E d h)(ok:onLeaf E d h j g):c.Claim j g B U:=by
 intro t wide seen q hs
 obtain⟨he,h₀,h₁,h₂,h₃⟩:=ok
 have ht:naL4 j g h.s h.v h.f h.rate wide (decide (25≤g)):=by
  cases wide
  · exact h₂
  exact h₃
 have hmin:((lo 0).eval j g B U:ℚ)≤t:=by
  rw[lo_eval,Nat.zero_add,Int.cast_natCast]
  exact q.start.le
 have hmax:t≤((lo d).eval j g B U:ℚ):=by
  rw[lo_eval,Int.cast_natCast]
  exact q.top.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h₁))
 rw[h₀]
 exact MeshBill19.glide.sound (r:=0) (w:=0) hp he hv hpos le_rfl le_rfl hmin hmax (simpleWitness ht hs)
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
def frame(S:Extent19)(f:ℕ→ℕ→Bool):=
 thru (fun j=>thru (fun g=>f (j+S.b0) (g+S.u0)) (S.u1-S.u0)) (S.b1-S.b0)
theorem frame_use{S:Extent19}{f:ℕ→ℕ→Bool}(h:frame S f=true)
  (hj:S.has j g):f j g=true:=by
 obtain⟨ha,hb,hc,hd⟩:=hj
 unfold frame at h
 have h₀:=thru_at h (show j-S.b0≤S.b1-S.b0 by omega)
 have h₁:=thru_at h₀ (show g-S.u0≤S.u1-S.u0 by omega)
 rwa[Nat.sub_add_cancel ha,Nat.sub_add_cancel hc] at h₁
inductive Fork
 | pay (E:Extent19) (d:ℕ) (h:Glide19)
 | col (a:ℕ) (l r:Fork)
 | row (a:ℕ) (l r:Fork)
variable{c:Crown}{S:Extent19}{x:Fork}
def Fork.check(c:Crown):Fork→Extent19→Bool
 | .pay E d h,S=>
  decide (valid c E d h) && frame S (fun j g=>
   if viable c.pane c.hot j g then decide (onLeaf E d h j g) else true)
 | .col a l r,S=>check c l {S with b1:=a} && check c r {S with b0:=a+1}
 | .row a l r,S=>check c l {S with u1:=a} && check c r {S with u0:=a+1}
theorem Fork.prove(hv:c.pane.has B U)(hpos:0<c.pane.b0)
  (hq:Piece j g B U c.hot)(hs:S.has j g)(h:x.check c S=true):c.Claim j g B U:=by
 intro t wide seen h₀ h₅
 induction x generalizing S with
 | pay E d p=>
  rw[check,Bool.and_eq_true] at h
  have ht:=frame_use h.2 hs
  rw[if_pos (hq.viable_at hv)] at ht
  exact onLeaf.sound hv hpos (of_decide_eq_true h.1) (of_decide_eq_true ht) h₀ h₅
 | col a l r il ir=>
  rw[check,Bool.and_eq_true] at h
  obtain⟨h₁,h₂,h₃,h₄⟩:=hs
  rcases le_or_gt j a with hj|hj
  · exact il (S:={S with b1:=a}) ⟨h₁,hj,h₃,h₄⟩ h.1
  exact ir (S:={S with b0:=a+1}) ⟨hj,h₂,h₃,h₄⟩ h.2
 | row a l r il ir=>
  rw[check,Bool.and_eq_true] at h
  obtain⟨h₁,h₂,h₃,h₄⟩:=hs
  rcases le_or_gt g a with hg|hg
  · exact il (S:={S with u1:=a}) ⟨h₁,h₂,h₃,hg⟩ h.1
  exact ir (S:={S with u0:=a+1}) ⟨h₁,h₂,hg,h₄⟩ h.2
def mainArea(c:Crown):Extent19:=
 ⟨1,3,min 61 (c.pane.b1-2),min (if c.hot then 37 else 24) (c.pane.u1-3)⟩
def Fulfilled(c:Crown):= ∀B U:ℕ,c.pane.has B U→ Site B U c.hot →
  c.good B U∧c.Pay B U
instance {k:Bool}:Decidable (Site B U k):=by unfold Site;infer_instance
theorem book(c:Crown)(x:Fork)(hs:0<c.pane.b0)
  (hx:x.check c (mainArea c)=true)
  (hp:frame c.pane (fun B U=>decide (Site B U c.hot→c.good B U))=true):
  Fulfilled c:=by
 intro B U h₀ h
 refine⟨of_decide_eq_true (frame_use hp h₀) h,?_⟩
 intro j g hj
 refine Fork.prove h₀ hs hj ?_ hx
 obtain⟨ha,hb,hu,ht⟩:=h₀
 obtain⟨hn,hj,hg,he,hf,_,_,_,hk,_⟩:=hj
 have hx':=hn.1
 have hy':=hn.2.1
 unfold mainArea Extent19.has
 dsimp only
 cases hm:c.hot
 · have hlt:=hk hm
   simp only[Bool.false_eq_true,↓reduceIte]
   omega
 simp only[↓reduceIte]
 omega
end Front19
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
namespace Aster71.Layers.Front19
/-- Preorder code. A leaf occupies 187 bits. Each 15-bit fork stores
its direction, cut, and the number of leaves in the left subtree. -/
def nab8(V:Extent19):ℕ→ℕ→Fork
 | 0,_=> .pay V 0 ⟨0,0,0,0,0,0,0,0,0⟩
 | k+1,z=>
  if z%2=0 then
   let b:=(z >>> 13)%64
   let u:=(z >>> 19)%64
   .pay ⟨(z >>> 1)%64,(z >>> 7)%64,b,u⟩ ((z >>> 25)%131072)
    (nd8x V.b1 V.u1 b u 43 8796093022208 (z >>> 42))
  else
   let a:=(z >>> 2)%64
   let l:=nab8 V k (z >>> 15)
   let r:=nab8 V k (z >>> (202*((z >>> 8)%128)))
   if z%4=1 then .col a l r else .row a l r
end Aster71.Layers.Front19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace Front19
variable{k:Bool}{E:Extent19}{c:Crown}
def Job(S:Extent19)(hot:Bool):= ∀B U:ℕ,S.has B U→ Site B U hot →
 ∃c:Crown,c.price∈nab3∧c.hot=hot∧c.pane.has B U∧Fulfilled c
theorem Job.col(S:Extent19)(a:ℕ)
  (l:Job {S with b1:=a} k) (r:Job {S with b0:=a+1} k):Job S k:=by
 rintro B U ⟨h₁,h₂,h₃,h₄⟩ hs
 rcases le_or_gt B a with hb|hb
 · exact l _ _ ⟨h₁,hb,h₃,h₄⟩ hs
 exact r _ _ ⟨hb,h₂,h₃,h₄⟩ hs
theorem Job.row(S:Extent19)(a:ℕ)
  (l:Job {S with u1:=a} k) (r:Job {S with u0:=a+1} k):Job S k:=by
 rintro B U ⟨h₁,h₂,h₃,h₄⟩ hs
 rcases le_or_gt U a with hu|hu
 · exact l _ _ ⟨h₁,h₂,h₃,hu⟩ hs
 exact r _ _ ⟨h₁,h₂,hu,h₄⟩ hs
def fits(c:Crown)(B U:ℕ):Bool:=
 if c.pane.b0≤B∧B≤c.pane.b1∧c.pane.u0≤U∧U≤c.pane.u1
 then true else decide (¬ Site B U c.hot)
theorem Job.pay(S:Extent19)(x:Crown)(p:Fulfilled x)
  (hm:x.price∈nab3)(hq:frame S (fits x)=true):Job S x.hot:=by
 intro B U hbu hs
 have hf:=frame_use hq hbu
 unfold fits at hf
 refine⟨x,hm,rfl,?_,p⟩
 split at hf
 · assumption
 exact False.elim ((of_decide_eq_true hf) hs)
theorem Job.paid(x:Crown)(p:Fulfilled x)
  (hm:x.price∈nab3):Job x.pane x.hot:=
 fun _ _ h _=>⟨x,hm,rfl,h,p⟩
theorem Job.provide[DecidableEq α](h:Job E k)(p:Front19 D H b u m see)
  (hh:2≤D.card)(hk:Flag D u k)
  (hbox:Site (∑i∈D,b i) (∑i∈D,u i) k→E.has (∑i∈D,b i) (∑i∈D,u i))
  (wide:Bool):∃A∈nab3,A.covers wide D H b u m see:=by
 have hs:=p.site hh hk
 obtain⟨x,hm,rfl,hp,hf⟩:=h _ _ (hbox hs) hs
 have hx:=hf _ _ hp hs
 exact⟨_,hm,Crown.use p hh hk hx.1 rfl rfl hx.2 wide⟩
end Front19
end Aster71.Layers
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 58000000
set_option maxRecDepth 48000
namespace Aster71.Layers
open Front19
def nag1:List Anchor19:=[
 ⟨9,3,72585,43513,-747187,9242,653,14860728,false⟩,
 ⟨4,4,67564,38909,-766893,14172,653,20531111,false⟩,
 ⟨2,5,64883,36559,-775448,16504,653,6618164,false⟩,
 ⟨5,5,50204,21643,-781316,30925,653,9118585,false⟩,
 ⟨9,6,49064,20920,-771687,31200,653,44188662,false⟩,
 ⟨15,6,31476,3385,-771653,48272,392,4509035,false⟩,
 ⟨16,6,28718,815,-771474,50944,392,4003537,false⟩,
 ⟨13,7,25945,-1255,-785016,53454,653,4228191,false⟩,
 ⟨14,7,25109,-2185,-781936,54204,653,4698030,false⟩,
 ⟨15,7,24280,-3108,-779828,54947,653,4983230,false⟩,
 ⟨16,7,23459,-4023,-777712,55682,392,4832428,false⟩,
 ⟨17,7,22644,-4932,-775590,56411,392,5139032,false⟩,
 ⟨18,7,21835,-5978,-773462,57134,653,5832381,false⟩,
 ⟨19,7,21031,-6876,-771329,57852,653,5842753,false⟩,
 ⟨20,7,20243,-7758,-769180,58554,653,6110932,false⟩,
 ⟨21,7,19478,-8474,-767008,59233,653,6445908,false⟩,
 ⟨22,7,18692,-9403,-764857,59933,653,6796046,false⟩,
 ⟨23,7,17911,-10229,-762701,60628,653,7114454,false⟩,
 ⟨24,7,17133,-11101,-760542,61320,653,7605969,false⟩,
 ⟨25,7,16358,-11970,-758380,62009,653,7777302,false⟩,
 ⟨26,7,15587,-12835,-756214,62694,653,8411134,false⟩,
 ⟨3,8,34327,8300,-806983,45411,653,8757965,false⟩,
 ⟨6,8,29065,2756,-802455,50415,392,5309752,false⟩,
 ⟨9,8,25648,-849,-797061,53574,392,5067418,false⟩,
 ⟨11,8,23966,-2625,-792869,55084,392,4987765,false⟩,
 ⟨12,8,22332,-4353,-791566,56632,392,5007028,false⟩,
 ⟨20,8,15776,-11849,-774626,62500,653,8065924,false⟩,
 ⟨4,9,28921,3221,-810431,50210,653,11450190,false⟩,
 ⟨7,9,23721,-2261,-806820,55152,653,10153977,false⟩,
 ⟨10,9,20358,-5812,-800393,58257,653,6869694,false⟩,
 ⟨12,9,17117,-9241,-797760,61326,392,6723433,false⟩,
 ⟨14,9,15577,-10875,-793426,62694,392,6819178,false⟩,
 ⟨15,9,14250,-12296,-791816,63935,653,6923460,false⟩,
 ⟨16,9,13505,-13135,-789624,64594,653,7156299,false⟩,
 ⟨17,9,12788,-13946,-787404,65225,653,7473514,false⟩,
 ⟨18,9,12083,-14745,-785172,65844,653,7817657,false⟩,
 ⟨19,9,11390,-15532,-782928,66451,653,8185201,false⟩,
 ⟨20,9,10742,-16274,-780639,67013,653,8576647,false⟩,
 ⟨21,9,10324,-16786,-778120,67345,653,9008847,false⟩,
 ⟨22,9,9642,-17562,-775865,67941,653,9430749,false⟩,
 ⟨23,9,8967,-18331,-773603,68530,653,9866128,false⟩,
 ⟨24,9,8297,-19095,-771336,69114,653,10312605,false⟩,
 ⟨25,9,7632,-19854,-769064,69693,653,10768085,false⟩,
 ⟨26,9,6971,-20609,-766788,70268,653,11230388,false⟩,
 ⟨27,9,6314,-21360,-764508,70839,653,11697760,false⟩,
 ⟨28,9,5660,-22108,-762225,71407,653,12168651,false⟩,
 ⟨29,9,5010,-22852,-759938,71971,653,12641612,false⟩,
 ⟨30,9,4362,-23594,-757649,72533,653,13115305,false⟩,
 ⟨31,9,3718,-24332,-755356,73091,653,13764566,false⟩,
 ⟨5,10,24145,-1134,-813249,54379,653,19652098,false⟩,
 ⟨8,10,18647,-7008,-809936,59619,653,13391223,false⟩,
 ⟨11,10,15369,-10474,-803424,62639,653,9017834,false⟩,
 ⟨13,10,12232,-13799,-800687,65604,653,8775148,false⟩,
 ⟨15,10,10739,-15386,-796306,66925,653,8803461,false⟩,
 ⟨16,10,9289,-16930,-794819,68289,653,8908488,false⟩,
 ⟨17,10,8451,-17862,-792720,69041,653,9127672,false⟩,
 ⟨18,10,7751,-18656,-790483,69655,653,9403727,false⟩,
 ⟨19,10,7073,-19428,-788224,70247,653,9756509,false⟩,
 ⟨20,10,6630,-19965,-785730,70604,522,10172333,false⟩,
 ⟨22,10,5542,-21241,-780944,71520,522,11787781,false⟩,
 ⟨24,10,4319,-22652,-776293,72571,653,12000511,false⟩,
 ⟨25,10,3696,-23369,-773979,73108,653,12495909,false⟩,
 ⟨26,10,3079,-24080,-771659,73639,653,13004977,false⟩,
 ⟨27,10,2468,-24785,-769333,74164,653,13525733,false⟩,
 ⟨28,10,1861,-25486,-767003,74685,653,14098093,false⟩,
 ⟨29,10,1259,-26182,-764668,75201,653,14993378,false⟩,
 ⟨30,10,660,-26875,-762330,75714,783,15137948,false⟩,
 ⟨31,10,66,-27563,-759987,76222,783,15686667,false⟩,
 ⟨32,10,0,-27919,-761032,76202,1370,17759329,false⟩,
 ⟨4,11,25974,-2039,-814357,52115,1175,47582869,false⟩,
 ⟨6,11,19475,-5477,-815961,58442,653,29093684,false⟩,
 ⟨9,11,12287,-13135,-813359,65372,783,15382718,false⟩,
 ⟨13,11,9180,-16430,-804718,68135,653,11353502,false⟩,
 ⟨15,11,6221,-19577,-801803,70922,653,11173768,false⟩,
 ⟨17,11,4825,-21067,-797325,72146,653,11251408,false⟩,
 ⟨18,11,3857,-22129,-795356,73028,653,11445842,false⟩,
 ⟨19,11,3196,-22884,-793080,73603,653,11729213,false⟩,
 ⟨21,11,2215,-24053,-788187,74412,653,12485280,false⟩,
 ⟨23,11,1036,-25420,-783492,75419,653,13409750,false⟩,
 ⟨25,11,0,-26738,-778654,76283,653,15315149,false⟩,
 ⟨28,11,0,-27114,-769843,76025,783,17793513,false⟩,
 ⟨31,11,0,-29186,-769843,75767,1175,29125261,false⟩,
 ⟨36,11,-630,-29301,-755788,75967,1436,40998472,false⟩,
 ⟨4,12,23104,-4157,-818206,54464,1893,56244619,false⟩,
 ⟨5,12,16451,-8080,-823880,61031,1436,29860006,false⟩,
 ⟨8,12,11051,-13856,-820469,66173,1109,25259123,false⟩,
 ⟨12,12,6402,-18787,-812391,70478,1109,18179394,false⟩,
 ⟨15,12,4915,-20368,-804088,71707,522,22145429,false⟩,
 ⟨16,12,2044,-23427,-804022,74492,653,13931066,false⟩,
 ⟨18,12,701,-24864,-799491,75663,653,13971428,false⟩,
 ⟨23,12,0,-26693,-787465,75934,979,24985179,false⟩,
 ⟨7,13,15127,-8983,-820309,61662,1697,43679935,false⟩,
 ⟨10,13,7830,-16656,-817816,68701,1109,24193623,false⟩,
 ⟨13,13,2433,-22429,-813423,73840,914,17803702,false⟩,
 ⟨16,13,0,-25520,-807045,76015,914,18770117,false⟩,
 ⟨6,14,14631,-12724,-825700,61723,1860,59276372,false⟩,
 ⟨7,14,9206,-14671,-825251,67062,1305,30829970,false⟩,
 ⟨11,14,4304,-19855,-819384,71620,1436,31605876,false⟩,
 ⟨13,14,0,-25099,-817814,75752,1109,26240021,false⟩,
 ⟨35,14,-630,-27188,-754809,74490,1109,70777505,false⟩,
 ⟨9,15,5896,-17654,-823666,69679,1697,41578731,false⟩,
 ⟨12,15,0,-25806,-821730,75317,1305,37622056,false⟩,
 ⟨31,16,0,-25385,-766906,73162,1109,64843535,false⟩,
 ⟨18,17,0,-24588,-811940,73759,1697,56472577,false⟩,
 ⟨6,18,51878,29685,-789432,22392,1436,169104511,false⟩,
 ⟨8,18,47079,24931,-794231,27019,1436,158305988,false⟩,
 ⟨8,19,37683,15159,-802648,35894,1436,169456491,false⟩,
 ⟨7,20,51157,29994,-789174,21985,1436,194427749,false⟩,
 ⟨8,20,45290,24033,-792104,27766,1436,183106082,false⟩,
 ⟨9,25,47117,25615,-794193,16248,914,238235954,true⟩,
 ⟨10,30,50011,32351,-791299,10663,914,272494363,true⟩,
 ⟨11,31,56567,39659,-782785,3500,914,288314458,true⟩,
 ⟨11,31,46591,28179,-792761,12702,783,266664610,true⟩,
 ⟨12,31,55353,38257,-783020,4628,783,287269326,true⟩,
 ⟨14,31,51746,34462,-781732,8063,783,280116327,true⟩,
 ⟨11,32,56046,39559,-784285,3500,914,289680794,true⟩,
 ⟨11,32,52446,35959,-787885,3600,914,280571529,true⟩,
 ⟨12,32,50460,33879,-786934,5500,914,276553889,true⟩,
 ⟨13,32,43216,26259,-791241,12658,914,267604677,true⟩,
 ⟨17,32,38965,20410,-788639,19807,783,258349787,true⟩,
 ⟨11,33,55525,39459,-785785,3500,914,287048435,true⟩,
 ⟨11,33,50025,33959,-791285,5500,914,276432902,true⟩,
 ⟨12,33,41813,25653,-796560,13626,914,266591260,true⟩,
 ⟨13,33,39906,23370,-798467,15447,914,262772718,true⟩,
 ⟨12,34,39385,23646,-801925,12533,914,258967486,true⟩,
 ⟨21,10,6148,-21857,-783275,71000,1631,10652963,false⟩,
 ⟨23,10,4947,-21930,-778602,72029,1827,11568539,false⟩,
 ⟨20,11,2726,-23448,-790613,73987,653,12079395,false⟩,
 ⟨22,11,1615,-24747,-785850,74926,653,12933150,false⟩,
 ⟨24,11,507,-26043,-781084,75862,653,13916543,false⟩,
 ⟨27,11,0,-27302,-779633,76111,1370,19257135,false⟩,
 ⟨33,11,0,-27396,-758095,75595,1077,34780462,false⟩,
 ⟨19,12,0,-25847,-797255,76278,653,14984801,false⟩,
 ⟨22,12,0,-25941,-788444,76020,653,15599364,false⟩,
 ⟨27,14,-630,-26906,-776347,75178,1175,55270414,false⟩,
 ⟨23,15,0,-24866,-788444,74371,522,63035145,false⟩,
 ⟨10,30,46596,27199,-794714,13648,914,248962938,true⟩,
 ⟨15,31,46075,27099,-781529,12530,914,247490516,true⟩,
 ⟨11,32,48546,32059,-791785,3900,914,271952573,true⟩,
 ⟨11,32,43646,27159,-796685,4900,914,258611594,true⟩,
 ⟨12,34,50876,35043,-790434,7542,914,278726955,true⟩,
 ⟨12,32,43560,26979,-793834,6900,914,262934895,true⟩,
 ⟨11,33,41899,25833,-799411,8126,914,261824130,true⟩]
end Aster71.Layers
end
section
set_option Elab.async false
set_option linter.all false
namespace Aster71.Layers.Front19
def nd8y(book:List Anchor19)(j g:ℕ):ℕ→ℕ→ List Slip
 | 0,_=>[]
 | k+1,z=>
  ⟨z%256,(z >>> 8)%131072,
   nd8x j g j g 48 281474976710656 (z >>> 25)⟩ ::
    nd8y book j g k (z >>> 180)
/-- The first two octal digits give the widths for the two price books.
A second digit of seven indicates that both use the same witnesses. -/
def nag4(twig:Bool)(book:List Anchor19)(g:ℕ):ℕ→ℕ→ List (List Slip)
 | 0,_=>[]
 | k+1,z=>
  let i:=z%8
  let j:=(z >>> 3)%8
  let right:=twig && (j != 7)
  let h:=nd8y book (61-k) g (if right then j else i)
   (z >>> (if right then 6+180*i else 6))
  h :: nag4 twig book g k (z >>> (6+180*(i+if j=7 then 0 else j)))
def nc8o:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e02e9c53e84032c1590212003a4afa620e80f2a818ca5f79152dad99c0042cc462f7c00edf7bed8cb03ca513d477de45b85b123000e0662950bc03c262edd2fc0f2805f6d11391685b27d200381317a94b00f225a2e07e03c9b17d4244e4589b39b0800e053e8907003cecef0de680f2585f2390f915b78da9b0038600cefa100f54021a61303c91179ca42e43a2c043f800e536093bcc03cbaeda903c0f2305dc0507914d5f377100390693916900f89db9c50003c871743540e4518df9ad400e5a0b50fbc03ea2b0b2ae80f2085c590ff913efdc4ce0039d923662b00fcbb32c3df03c7d16e8f3ee44debb6d2400e97dbb244403fd210c327c0f1e05aed0f7913049f9df003b02116aa4010250f73f9203c73168d33ce44a338dc8c00ef26f5b74c0417ed1be1dc0f1b8597b5fb90c4e1ab08003d7e65cf6b0105919bca6a03c69163283be44669f11f400f7a12571ac043fbc6ee79c0f19058161f791121bf513003f4aecdd880116b103761603c5f15e043ae442a00b19401040d7883f4047c43959ce40f16856f5ce79103f1f16200436f232b760129b2d5020d03c55158bf38e440d932658011b5ae2fa7c04e0019ed2200f14055644df9102b5e9e1004b51a4a299014a5210e56503c4b151d936e4404c3cb540146c7fa07300588addfbe640f11852ef4d790ffb18db7005a3899c9070182234e8edc03c411457634e43f36bf1f8018df7607ac80692a9b587ac0f0f7cfbe0d390f7b72cd8006a78cad9ef01bdfd5dd30b03c3df385133e43ca15e0b401ca297186f0076bea356d4c0f0f7cc61ccf90ed47d0e9007bf010ea6001fc6f2fb53503c3df2a9f32e43a00567c0021be121c890088d961810f80f0f7c8e84cb90df497f8d0081c3568f27020c36d12bb203c4571c8532e4368d188ec023629469a3808d1ab40b31c0f115c55447390d5123e99009b8bb941410263b24243c003c4570dfd31e43393c46bc026d3a38ad7009742e55b3280f12c41a60c7908d402fa100adcc4b87690285a4f82a9e03c4b0ff1a1be78e38
def nc8p:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e380d253f6d300b3e609f33b00bd32c7e158044b9063257de43a5df731801bf6d644efc02f981d0dd40112d02868df79197aa096400302d325af500c22941fa37044af1855352e464229833800c1c68ffe08030d2ceedcc4112a8609ad47918aa1101200306bee0a9400c477ab358b044a5181f951e461292856800c19aa7466c0316a9f39a38112806061e0f917e942eeb003064301bf000c6ed2ab1c20449b1811582e45e1bb04a000c197a6eb44032118a7a43c112586028d479172334c8800306de3782000c9bec1ba21044911803150e45af82bd3c00c1fbebb9d8032d8e9a1658112305fefd43916575aee600309c6152bd00cd436b64c20448717f4d50e457bc3d32000c32813b8d4033dbf980608112085fb6e0b90ecbbc8a9003184af963500cf031ffdf10447d17e694fe4546515e6000c5a565067803541fb30e48111e05f7dd3f9149ddc937003224c8521600d8a1619dcc0447317b8a81e45081603d000cc342977540373cd9a53f8111b85e41d3b9139fe79f900342fa6bffe00e2284678cb044691765280e44c74f0e5800d658d0991c03a1e2f62290111905ce2137912d8b3cf600375e5bc94b00f07b8bae3e0445f171177fe44b51192dc00e6b8fa0ea803eabf345fcc111685bb3d33912cc0e831003cb3668c8701076694e27b0445516bc84be44af49348c0102ed6388f4045de7a068901114059e392b912a4662ec00463909cfd7012c2da1ace40444b161a849e44a2925260013584634320051c92d9cde411118d6e3d2791234b2ee500520adfed5201581d8b5b4f044463553548e447797610c015d556bc4f405acdbb6306011118d3afd23911874f954005d5f806e5c0180d6fa22c6044463482e47e444bdb5afc019147099eb40665f63c376c11118d05f91f910d6a8c1f006c5f4fcf8301b5cd17a5880444633aad47e440f4ee38c019f7562718006873fb28d8c1113acceed1f90b15ce3710071916b3e7601b666d672d40444eb2ca832e42b89bf13401edd3f33cb0075b69b061881113ac95f11b90aaea69110087208a3a4401fcb652a0990444eb1e2a46e429ea1860c025418ba301408a559c30ab41113ac5af8c790e6e3c0870091ad3fa3c20225f424abcd0445510f2745e78e38
def nc8q:ℕ:=0x38e38e38e38e38e38e38e38e38e38e03c251ee08024d8b38275c02732ca58918133201b42547910062c8bd006bac3cb6c6009daa5ebfe704cc30963651e445990776401251853fcf0027a746234cc132f837d294791bac0743e002a5b92ae0a00a12571039a04cb918a0a52e46d2e387d400a95dbfae000288390e24a0132d0626614b91ae9fbc9d002a540d09e800a2fd49b1b704caf1892652e469c861c2800aa4f75afbc028fcda5554c132a8618f94791a0e77000002a95f6ee9f00a4fe6da20104ca5185cc51e466a65a22c00aa723b881802987c06f2a413280615694791943681d1002aa9c6f4f300a75dd9045d04c9b184e851e4636f6e9c000aafe706bd802a30deba98813258611d94791872dfc6f002ae088c67000aa5a93c97504c91184045ae4602186b7800ac3e21631402b0bfe6adbc1323060e496b9179c4cf1e002b500a4e7c00ae5277846104c87183205ae45cba2d6d400ae97ccee4402c34c2447d81320860ab96b916bf04aa4002c15b43dfd00b3c4fb9cf504c7d1823c5ae459367946400b291c11b3002dcfce81cec131e0607296b915da3b262002d588bfeb600bb5eb4765804c73181585ae45592ebfb400b8e915f56c030122ba81e4131b8603996b90ec0d3d19002fda32f80500c3de9271af04c691807485e4555fc61f000c3e9f28e4c0338120470f0131906000a13915604e72d0032e6e0d4a400d73ccfb93804c5f17f9084e455a7dec6c00d54cc402b4038a8503185c131685fc7a139156184f610038c9bc728a00f0dcff7f5e04c5517bef59e45521e9ce000f65dcc7824040bea9f7e78131405d8f96391504be7650041b28ebab50112266ab08804c4e7704658e4391f69a2c0118a3d37a5c046a14d2111813139da88d5f91451dc38900498192d10d012e35400b7004c4e763e256e44fdc8b0980138bb11509804fb38756a8413139d760d5b9139b7f59c00538161980301518763c1fa04c4e7570456e44cfb8b4dc01666aeb6c24059b241a5ca413139d418d57912e18e3c60060a24ef3da017f167dbd9504c4e749a947e448fa27c6c016f66abeeb005a9430f202c1315fd0b2157911e3c756000630908ccda01822ad43a2704c57f3bbd55e446208dac401ad7c5468a8067635d0e0bc1315fcd2515390c242a0f900763004e7a601b70d58027404c57f2d4146e442bbf527401cd29ae5d0806c6ad5598ac1317c497415391052e251f007e3684444101d395bd3ba304c5f11e3053e78e38
def nc8r:ℕ:=0x94b22911c010dd07a4518011090da35dc954b01f48547924a9674290044a0b4054b0044a9e8234c2552707b1d51e78e38e38e38e38e38e38e381155e898a0072726bc3bf00842cbb04f1054d70800e52e446a48d9e8019172bf41cc021365a63fbc15348248c94b91268c464e00504155ef6a00858c78e8fb054cd0b79352e451ac6609800c920e4231002196774cbec153204a5214b91de44fcd10025c2af0e8e00881ba9feb4054c318ec152e47604a68a40097042a073402236a58f060152f86393d4b91d1cf63a20025c0d472f40089a157a32a054b918ddd52e472deaa45800970d2f083c0229d272b7d0152d0635ad4b91c513ae8e0025c9399ef3008b5791b111054af18cf952e46f4e56a800098377b4db002313090ad64152a8628454791b6b0259500261efb55f3008d5ec67821054a51899f51e46c048f5d40098dfda8ca8023a4a8ce2a815280624b54791a95eaaf600265ae013c1008feffb907c0549b188bb51e468a518ecc009a27afc0140245ff78da70152586212547919bb248110026c7acb5fd00934cd41f9405491187d75ae4652dc8338009c5c13cdb002558b00ed101523061d956b918da19c3800277b32fa530097cf1036fe05487186f35ae4619c12bb8009fdfd607e4026a874e08ec1520861a056b917f219c22002892050dd1009def25a5590547d1860f5ae45e1658e2800a544bdb7b802875411899c151e0616756b9178b5d5bb002a51b2d53100a6a7333605054731852b5ae45e48175c800ae2b8d32f402b18a775e98151b8612e56b91799af460002d0ae7ba6a00b34209b14a05469184475ee45e89fdc9c00bb9314c70402ee5267e2501519060f557b917aca3ec4003132af02db00c5c73c00f30545f183635ee45ee15093c00d0667c17840349ce2c3e101516860bc57b917b13d427003719db82cd00dfc723779a05456b827f5ee45dff77ad000e45017597003a5cb47603c1515ae08357b9172ff3935003bd42922a600f40d0a340605456b7db15ee45b4c2843000fc8e4c311403ff10d293dc1515addea17791675285ae0042da989223010ccd41933205456b717f5de45858db5c8011c2f637760046d82ae38c41515adaccd77915b62d386004bcddea102012bc39fb7d005456b64c356e45554692280144f04764bc04f92eea083c1515ad78c573914f32bcee0057780a85c901536434851005456b57835ce4511b60b9c0149dd7ff07004f8c72f5e1415184d42b157913e78ece70058b4600fb901526f03b4d605461349ae55e44e1b65248017fa9a630fc05a61e2325b415184d0a096f91324d2df500684fa765aa0184156e108d0546133b2c54e44a833f8d40197fb3cb6bc05dd8d8449dc151a44cec5539e38e38
def nc8s:ℕ:=0x38275cc799f003b27e51b48003c2c9b341625d270833052e49d05dba7800e5e2b738cc00f23d9258c09748821cd9479272cc548b0037a5ea7216003cefd3838925d1d08bd051e49ae8fe07000dfaf8b905400f541783a2c9746022c914792629f985a0038dde0b5bd003dae0656a625d13088c151e49664d3dd400e75d0dfa2800f82d36a89c974382197547925085da37003ad592280c003e6599091c25d09083f951e491dd3b6d800ef730e9fc800fb04c3e040974102065a3c91dd3b6d800ef730e9fc800fb04c3e040974102065914923e5e44e4003ce9daaf60003f1992bfc225cff07f3244e48d5104ffc00f801f3662400fdca26be8c973e81f339f7922c2887b7003f1ea0b72c003fc9fe18bf25cf507a6b7de78e08b297f7fc00d95e7fd4b401032b21e47497398239b5f79141af36060050a096e62a00718cd7e39e05ce10a74295141af36060050a096e62a00718cd7e39e05ce10a7425f2451ec8c8e8011b7fde9d5401c86fd242c4173702fa2a4851ec8c8e8011b7fde9d5401c86fd242c4173702fa294c9155627bf50038eca52f170072b1d35d7305cd70ee4452e45af143d7000a764d37c7c01cd5150f95c1734851bc94b920248b8c300220919ea9d0074a233ce4b05ccd1937852e47efb0d488008827b8de9001d50dac5ca01732064c194b91f57f957200220cbdda950075ed8f1d2705cc31929452e47bc08e4800088497aea6401da8ecc49b0172f8648894b91e873756500221b89345f0077689a906405cb9191b052e47874a51600088a593a99c01e10260e188172d0644f94b91db1ed3e100223d05c0d700792fd427e505caf190cc52e454ed3b7e4008abc7ccd4001e5b9374380172a8637918f914e2ee86d0022d3d53fdc007a9617f4b805ca518d7283e45226d568c008c0c472ec801ef9a5c7d6c17280634020f91be23879d0023188cc64f007e46bc071e05c9b18c8e86e46dc2460a0008d86e596e00200212512bc17258630714791afd607cb0023bbe7173e00820cd0dd2705c9118baa86e46a22457080090a7e457e802117fd3ddf81723062ce21b91a120e62d0024af7306cf00870fffd0fc05c8718ac686e4672402cfc00955af70ffc0228f3c8088417208629521b919ce3527600262ad76abb008e0a5c98db05c7d189e25ae46750e1ecc009ca7a698f4024a002ecfd4171e0625c16b919db2536200285db2c1520097c49173f205c73188fe5ae4678c6a5d800a74bfc2c5002782a6c1334171b8622316b919ec3daf7002b9aeb152600a595ecbbf905c691881a62e467daeb30400b733141c2402bb0bc2210c1719061ea18b91a02c7547003089293de700ba12b6396b05c5f1873662e467482cbe400c8823472b00305aebaee181717be1b118b9199f775ab0033d38a3c2600c94b829c3405c5ef865262e465b278d6800d6c588b3800347b978237c1717be17818b919397e1d40037c022f7f600db70164abc05c5ef856e62e463f9f497c00e8a13aca180397ba6a18241717be103d8b9189caf8ba003d88dce7cd00f18308d86f05c5ef7df962e460e6a4f5c01055823a49003f9afa50eac1717bddef58b917d550d5b0045a3b44ad1010ce31d52b205c5ef715861e45dc020770012a1e12b4740474bfbb13ac1717bdab5987916b6b2f6e004623bb93fd010aee67ed3705c6a7642c5ce4594fc70c8012bd70c4bec0469475c222c171a9d755583915f0436220050735906c4012bad110c4305c6a7566255e4562a3bea8015b1bab223404fd7c05655c171a9d3cc583914fd0e8c90054a7400e1401345fcc4e4405c73147d35fe4525e41268016ddde6e0c405225a522048171cc50115539e38e38
def nc8t:ℕ:=0x38e3829146daf4003442fe1c960035ac92e24d2651d088e652e4a3994513c00cc0cc4d2c400d7d961341c99460231294b928bd3b13e0031a96c2c7500363e2f19c5265130902152e4a26800a0800c0d611a20000da17850eb499438252054b9287d61a24002ea4cfed1d0036cbc4471b265090998351e49fd1274bc00bc38c660f800dc49cbc47099410260094792755f2746002fdd83400800375745724e264ff0953651e49c79ffdd400bae547df8400de74e3c0c8993e826349479268ba6bb0002f4a81c6100037e2809365264f5096c551e49fba76fd4009ca7a056ec00e0a62012bc993c02dc1a3c9fba76fd4009ca7a056ec00e0a62012bc993c02dc1914928b44badc00229b12983c003872d4e6c4264eb0cfeb44e4a3ef899c400805e9f3ca400e2f08b6b6899398382d1f792962a017a001d69f72925003908124628264e10f5ef7de4cc2aa0bdc006a101ca1d400e62d15cee0993704462df7935c1cfa8800177751fc2c0039f44bba19264d7136c17de4e5b74ccbc0050e0721afc00e9b7fbc3b0993485ada513918f65b903001f1352c0eb0065cc8f1a69064cd1974b63e46277d3eac007c700c33140199a23f582c1932065b658f91844fb174001f283ed456006712213aaa064c31966763e45fad67880007ce39ff21c019f31843178192f8657d61b91fec1fca7001f361c4271006926ade31b064b91958352e47df562260007d479e980801a844786dc8192d0654454b91f0d5a2e3001f754f08c8006b18419787064af1949f52e459d613f90007fb167a2b801ae9d8e58e4192a8646dd8f91e123b5e2002008d95dc5006d8f7060a6064a51914565e4767a50d3400813128736801bc35768538192806434d9791d297bf0700209dd033450070c01222e90649b1906165e472cb83abc0083fe92bc4401cac078f94c1925863fbd9791c3ab019800217478b4f80074e7ea0db20649118f7d65e4705543fc400881db8628001de17cdef801923063c2d9791c19de06e0022b9e9bdff007a941d682d0648718e9965e4707ca8e3c008e36fc4d5001f87b598448192086389d9791c254c2b5002489e03107008240530ccd0647d18db565e470b1788cc0096dcd61ab4021c690c1cd0191e06350d97914621d21c0027522ad500008bbc828f910647318cd187e4517f1e0a000a435e46cf80249f3f3a6f0191b86317e1f91c4884233002aef7e94cf009c00fb52620646918bed65e470b35f8f400b287294b6c028c4056b50c1919ce2ded9791bf95375a002dfd0c678100a90b528ac60646738b0965e46f163ec9400bddd7929b402be331d2f681919ce2a5d9791b918b352003114adabd600b6a5b7f0920646738a2565e46d751233c00cb6687d84002f9a9b9b62c1919ce26cd9791b28ba3bb0034cbb612d700c6f2d52733064673894165e46bcfaad6800dbc5765a2403416cfc3e8c1919ce233d9791abed460e00395249bcae00dac57c3b7b064673885d65e4697d2f0e800f2bb86ffac03992ea6cd541919ce0c2d8b919f6cfa8100409ccc25d500f3285d04ba0646737cb165e46634ece2801144197a034040667150a741919cdd8dd87918cb0c3fb0040870c48a300ef3ed5383706473b6f8d64e4618f37130011360c5e1d003f27d428bac191ceda2e193917fb2bc710049bfa2c72c010ba3c03c8206473b61bb60e45be403580014d56bddcd40471656cd54c191ced24f56f9156a9759b00583c74cc3f0110a632b76f0647d1263253e44fe87d44401a3e996d0bc0485515da8a8191f440d9d4f9e38e38
def nc8u:ℕ:=0x38e38e382a8cd9d1e002f1a87495e00300c301a4d26d1308c5352e4a9290dfb000b8dd06002800c115125cb09b43823bd14b92a0af8e51002d421b522200307d888e9c26d09091e752e4a7403397400b0ebf782d000c2dc2825e49b410254f14b92999855cf002b1fffbe7e0030f019d26626cff0990052e4a5a0d2cb800a7c51b67dc00c4aa1f45f09b3e82751d4b9293cd9e870028ad3109ef003165cac37026cf50a22851e4a4607c848009d4b9d413400c68759f69c9b3c029ef947928fb615e60025e19f522b0031e0a345c926ceb0ae3251e4a39ed95e800915fff6e5400c886f4e2209b3982d6c547928deeec440022b4fb52f200326635ea8c26ce10be7a51e4a38bf5ea00083ddb3d2f800cabb45ff089b3703237d13928f681e65001f1dca6bfa0032fc8503b326cd70d55244e4a474e6adc00749a09ccd000cd41e7337c9b348391c9f79295bdf60d001b101785a80033ac278a8f26ccd0f7237de4c968b81a000633b8f9bbc00d0ea3045709b32043afdf79347149f160016711112280034b9546b9f26cc312d627de4dcb64d66c004fb1329cf000d52ec68a589b2f855a55fb93adf912b700113d4a81500035f8154ec726cb9190b251e461e70256c007498d11e4c0179e0f4c6a41b2d0663918f918197e6cd001d5a55957d005f9714b73d06caf1987263e45ebe3cc40007714326350018368030e541b2a8656298f9174dde668001e0fb4c8ca00624715c05606ca51951866e45bad381c800799fe57204018f9165b6141b280652999b91687e0970001ecff553b70065b975760206c9b1943466e459f71cff4007d4c08963c019f7f1ff55c1b25864f099b91e6f0f955001fd2d0e100006ae8429e5d06c911935065e479ce3c4200082164aed3401b713de41f01b23064b799791e78d3a07002157d073900071123dc22f06c871926c65e479fbceadc00893fb4cdac01d39cca1ffc1b208647e99791e860919200237618f6050079616d925c06c7d1918865e47a38c8280009353cc231801fa9d5b43341b1e0644599791e9791bc600267a7c27530084eb92ef0906c73190a465e47a434604c00a0b3722944022dce41827c1b1bde40c99791e5c52ce100294810075700901ab01f0b06c6f78fc065e4789e6823c00a9e9cb9f70025484ee02b01b1bde3d399791df2a5ff3002bc6b47048009a9265cd6f06c6f78edc65e476f5d5d0c00b4bfd533100281eca509401b1bde39a99791d8807210002eb9cc412600a6ea8fb5d306c6f78df865e4754966cf800c1a1df888402b7c8de1e7c1b1bde36199791d1c6bcfc003240e728f900b5a6c5992706c6f78d1465e47398f02f400d123c089c802f8827e82341b1bde32899791cafc8f2a0036877c211800c77cc036f706c6f78c3065e46dbefa89800f4ed4041dc03466f0b748c1b1bddbd158791c18537ec003c75ff490900dd62812f1f06c6f786b865e4492ef9fe00168e1851c6403a05251b6f01b1bdc3e22405be4bfef0013b29c43d700331fddc4adc1b1f3c3e214c911a4c36b800573264f31b00d623a41e3c06c7cf00069011a4c36b800573264f31b00d623a41e3c06c7cf0006532445d9ccca0016f3876661c03872585a6b01b1f3bf9da4045d9ccca0016f3876661c03872585a6b01b1f3bf9d94c910bdabda8006dc9632bf300eebc90d87206c7cede409010bdabda8006dc9632bf300eebc90d87206c7cede40532440d1fd27801fb3828222403f5491708a81b1f3b28054f90fdce1dc0008ca292d87f010dd5eaf39906c7cec03d53e78e38e38
def nc8v:ℕ:=0x38e38e38e382bcb5935f002b3b8ab4ee002b3c23433a2750908dce52e4adce8ef2800aa9e62e54800adb758aa789d41023e8d4b92b1e550e5002a07d048e5002ba03b21cf274ff091b052e4ab2db03fc00a572b1997400af5253b2909d3e824ff14b92a7b505da0028a595d981002c0acbabb8274f50968e52e4a8b983a88009f863eb3cc00b10c8d57b89d3c0265c54b929e4d0564002710bec71e002c7ef1b3b4274eb09cb152e4a67cc47000098c986b7d800b2f955823c9d3982816d4b9295e075c5002545d29e8b002d023ccf56274e10a48151e4a486993ec00912a61b60000b52df30a409d3702a4dd47928eb191f200233feb29ee002d9b0fb332274d70ae9751e4a2eb32508008894d032ec00b7c8533f189d3482d3014792892170410020f91d0975002e51d76f85274cd0bbdd8f2892170410020f91d0975002e51d76f85274cd0bbdd4524a1c90e84c007ee9f507bc00baeef35bcc9d3203108d139285caa7ef001e683120c6002f315a7ba2274c30cdd67de4a14ecad2800740120aa2800bed1d914489d2f836555f792859bd1ff001b80dcfa5f003047032de0274b90e71f7de4a1c9926f400679e15964c00c3acccf4cc9d2d03dfa1f7930c25b1f70018292c286f0031c7830f60274af10cb57de4c970513a40059453ba2e400ca8c30200c9d2a849c2df7934a2bef520014559f0c8b0033a18d3b81274a5149727de4e10fef6a80048c7baa3d800d347e1266c9d2805e145139188ceac62001d6a45218d005dad1143080749b1980766e4621819e300078115d8470017ffc3a71d41d25865e559b920d68154b001ea1af7fed00631f35983f074911972367e4836e6ea60007dc56823800198d00f41101d23065ac59f920e1962f4002064b0db260069c36bae55074871963f67e483a2296e000860cfbf60401b79e2bec181d208657359f920f0959f10022d6b944950072c20ed3a00747d1955b67e483e768d500091af70787c01e1fc6c54601d1e0653a59f920c915ff000256759b3b2007c648ac78907477b947767e4824d6bd8c00999094bce402016de273a01d1dee50159f9205d6982c00277495d82400849fa7854f07477b939367e4809d024b000a26b3bf2680224e6ae911c1d1dee4c859f91ff0df0c00029d9513414008e336abb7607477b92af67e47ee90f2dc00accbd91b68024e611899c81d1dee48f59f91f836da51002cab0d645f0099756ee41407477b91cb67e47012545dc00e590d12ddc027d938097e41d1ded03796f91539c1217003e9282943e00a59a13032307477b313d911b28ff19d003e6ff24c7400a645adc87007477b313d53245369edc24010db91814e402b4c092a2e01d1dec975e4469ece1f0c010d2ef7af9c02b763734ac01d1dec975d4c91bdec66bd003e9e58d3a200b682c2f9e407477b4a365be44e60248d4015e3c86fddc02faf84c12f01d1debd12e444e60248d4015e3c86fddc02faf84c12f01d1debd12d4c91347a8dab005e62d05c6f00c9032d48fa07477aecf5901347a8dab005e62d05c6f00c9032d48fa07477aecf5532449efae40c01770379f60802e5880da5c01d218b660a4049efae40c01770379f60802e5880da5c01d218b66094c9122949c4900656a5c2bb800c2a3d472dc074862d16b90122949c4900656a5c2bb800c2a3d472dc074862d16b5324462f565f401d635ce58c003338752c9081d218af12a40462f565f401d635ce58c003338752c9081d218af1294c91161864ac007bae9805f600d851fa03e2074862bb97901161864ac007bae9805f600d851fa03e2074862bb97532445998137001f4884b9d140394890877041d218b0cd54f910bf4fab10081bf70e1b400d9d9313441074910b1175fe78e38e38
def nc8w:ℕ:=0x38e38e38e38e38e38e0ae605258c009d5cb3f06c009f4b1b437c9f3c0246394b92b306b8330026f4e9ffdf00280f64e9f127ceb0931d52e4ab2a57ab4009a3204942c00a142dc90f89f398253714b92a66b6e4500261d53f4030028979b0a7127ce1096d352e4a8132651c00969ea02c2800a393c1c4749f3702641d4b929a57277d00252ac818fc002939b307b627cd709b8252e4a5230385400929a383aac00a65bf821249f3482793547928ef22eb000241a3c69ca0029fe070d6227ccd0a17551e4a26364e6c008e15ff7b1c00a9c088257c9f3202941d47928467b3060022e76d2403002aeec2997c27cc30a91551e49fe2380700088fc787eb000adee1262d09f2f82b6d147927af8367d00218bb512f7002c18450dd127cb90b2fd8f27af8367d00218bb512f7002c18450dd127cb90b2fd45249db0d05e800832f8a4ed000b31cd9fa049f2d02e445139277f61563001ffe686fee002d8fbbcebc27caf0c0317de49f7d0b288007c8776fc2800b9d3034e7c9f2a83224df79284dfb82d001e3478539e002f7666fb7427ca50d26b7de4a338bbb380074d0d7f1f400c265640bf09f28037859f79296362c46001c1eb97f5c0031e34a5c1227c9b0ec127de4a8479c33c006bc5fac42400cd6d062b949f2583f42df792adf7fa980019a919391d003509fe4aae27c91111fa8f2adf7fa980019a919391d003509fe4aae27c91111fa4524af50a4990006107ea5c5800dbea311d249f2304b11e3cd82cc887c0060d39ceaf400dcd8b9273c9f2304b11d149390c775260016a67904eb00398de62fda27c8714e1a54e4f33a9b3040053b85bf7b400f14b1519c49f2085eb960b92f1432bca00143275add7003e202def9e27c7ff992e87e48c261fab0008beb4798f001bed707d9081f1ffe62f19f922d2888810023dde66b2400731e244c6907c7ff984a67e48a6d58a74009347097cd001db170dff501f1ffe5f619f921b652c22002759880a3e007aa477981707c7ff874667e488b152760009bcc55a53c01fbb9c192dc1f1ffe5bd19f91fcc59947002da6e47da100834cf3f0b407c7ff63dd64e45f3eb7ae800c9fb27d9d0021e8945d5981f1ffd2e9a507a1f7871c00c99424199802208d81cef41f1ffd2e997c9167ec6a8e003f58d2f724008ce5bd36ba07c7ff0f2694167ec6a8e003f58d2f724008ce5bd36ba07c7ff0f265f24596e7295401044fd13034024ac41152b81f1ffc448250596e7295401044fd13034024ac41152b81f1ffc44817c915f2fb892004651b394db00990080d5be07c7ff05a29415f2fb892004651b394db00990080d5be07c7ff05a25f245590d872c013962e7bf48027f9f7177481f1ffbcd5a505590d872c013962e7bf48027f9f7177481f1ffbcd597c91506084b400549522c09f00a7812fef1807c7feea56941506084b400549522c09f00a7812fef1807c7feea565f2453503845401627a3d51a002bf9774df381f1ffba54a5053503845401627a3d51a002bf9774df381f1ffba5497c91473f20e2006063b7d82c00b92f3514c407c7fee01c931473f20e2006063b7d82c00b92f3514c407c7fee01c5f2450213f10c015f3e3088f402a6a851fa381f23db7e364c50213f10c015f3e3088f402a6a851fa381f23db7e357c913d67853c005c1def11f000b1ea9c674507c8f6ddf19313d67853c005c1def11f000b1ea9c674507c8f6ddf15f244b856d6ac01c60abfe36c02ebfa1adc441f23daed05a39131f2ccaa006d4adc030500c520d1fdb807c8f6cc0f69e449b0f2aa402035fc11d5003417bf329f01f23dad4d5a391215d5d90007b6a3bf50700c532dafca307c9b0b19b68e78e38e38
def nc8x:ℕ:=0x38e38e38e38e38e38e38e38e38e0a96b5c89c00963647d194009817c7f3cca134824b1d4b929e40edd700256e9edf34002674db0da7284cd0942d52e4a5bc40718009536e555f8009bbdc03184a13202571d4b928fbf3d5e00252a9fb89d002777274e62284c30979c52e4a22b352bc00941546475000a036d12c48a12f8266cd4792891f8d400024ddb74f0b0028babfaffd284b909c2c51e4a2d0e2a4c0092cc6b848800a5f27bdb78a12d027c1147928dc8be4b002485984879002a55355fbc284af0a24351e4a43012d7c0091532360a400ad1fda78e4a12a8297e947929432db3f0024205f4185002c5909f095284a50aa3d51e4a60dddd68008f9e1b37bc00b635e16784a12802bc9d47929ce0ac6b0023aa333484002eeb6c96f02849b0b4d58f29ce0ac6b0023aa333484002eeb6c96f02849b0b4d54524a89235cf4008d9ddbe09000c1ea0c30c8a12582edc23ca89235cf4008d9ddbe09000c1ea0c30c8a12582edc11492a88dbf1d00231ed4ed040032443c9741284910c3298f2a88dbf1d00231ed4ed040032443c9741284910c3294524abf5161a0008b3dadb3f800d152629484a1230331063cabf5161a0008b3dadb3f800d152629484a1230331051492b78c69f300224177358d00367aada8b1284882d7648f2b78c69f300224177358d00367aada8b1284882d7644524af6bcd85c0083a7f384ec00dfddbd53a4a1220b96623caf6bcd85c0083a7f384ec00dfddbd53a4a1220b96611492c4bba4e6001f8188cc3b00398d89009f284882f5fc8f2c4bba4e6001f8188cc3b00398d89009f284882f5fc4524b3369358c00781ba735a800ecfe037ce0a1220c245a3cb3369358c00781ba735a800ecfe037ce0a1220c24591492d63f1a25001c78b0cfeb003d10339f5d2848831f9b8f2d63f1a25001c78b0cfeb003d10339f5d2848831f9b4524b84aa36f0006b55332c7800fc0baadbe8a1220cea1248e560a2530006b152b2d8000fd353fb050a1220cea114c92d1242a5e001d30c4ec2e00411220799a28488327f98f2d1242a5e001d30c4ec2e00411220799a28488327f94524b084a6400007ebd8dcf7c010d26ade71ca1220c5e4e3cb084a6400007ebd8dcf7c010d26ade71ca1220c5e4d1492bab7f8c700210a87caa60045b004398d28488313e48f2bab7f8c700210a87caa60045b004398d28488313e44524ac981b274008aceebdac801211eacbaf4a1220c3a8a3cac981b274008aceebdac801211eacbaf4a1220c3a8914917f2c717e003eb782bcfc0082e5a4885108488309f567e45eb3cd8f401077e49348c0220d80a955421220c1732585eb3cd8f401077e49348c0220d80a955421220c1731a89170714ae40049f9b30229008dfcb5afb3084882f10596170714ae40049f9b30229008dfcb5afb3084882f1056a245abd3a7b8013c3782a01c0251405e0b5821220ba7e2585abd3a7b8013c3782a01c0251405e0b5821220ba7e1a891666966a10053d047e599009b40a1e0c1084882e57a961666966a10053d047e599009b40a1e0c1084882e57a6a24580f5da50016afffa9e6c028b8b81a6c421220b7315a79157541de70054904eb97300953ab8709a08498ad75269e454aafda940167e7266828026fd25eba2c21262b482da7914ec4787b005f1c015c3200a35658669e08498aceb869e452a8c6b3c01943df2902802addd1c5c7c21262b2b5da7915568712c0059fe61170200b47e2a035808498aef226ae44e4b3bbcc02056fa0d55c02f9a311610c21262ab48da39e38e38e38
def nc8y:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e0ab870d508009a8d9e66f8009b3d5a726ca32d024b094b92af45afd20026e48d905a0027b4cf675f28caf0946d52e4ac311eec8009caa0231a800a2d8a54198a32a82598648ac311eec8009caa0231a800a2d8a54198a32a8259854c92b2a065e3002776633d9f0029d7eebb4c28ca5098a7922b2a065e3002776633d9f0029d7eebb4c28ca5098a75324ad39fea14009f230cb94000ac7ea234e4a328026d354792b7ae419e0028224bf62d002c94251b6028c9b09e6451e4aebf559cc00a2110b03bc00b8f7616da8a3258287fd4792bef34bba0028ef9b81a700302760341a28c910a638922bef34bba0028ef9b81a700302760341a28c910a6385324b0355291000a1cb76b72800c5f1a50808a3241ab08a48b0355291000a1cb76b72800c5f1a50808a3241ab0894c92c2a5f4670027cd1159ab0032c87301d028c906b2c3922c2a5f4670027cd1159ab0032c87301d028c906b2c35324b132c7b44009c7e09920000d0a5b5d254a3241ae81a48b132c7b44009c7e09920000d0a5b5d254a3241ae8194c92c74d70e400266963fa2c0035a14521e628c906c203922c74d70e400266963fa2c0035a14521e628c906c2035324b28d343780096a963cf6c00dcc894c398a3241b2b5248b28d343780096a963cf6c00dcc894c398a3241b2b514c92cd8c77810024e1776dcd0038de7d44c928c906d49b922cd8c77810024e1776dcd0038de7d44c928c906d49b5324b458a65c00090391aee0400eaa43b8b40a3241b7dfa48b458a65c00090391aee0400eaa43b8b40a3241b7df94c92d5c60c8700232faf8090003c94f84dd428c906ebaf922d5c60c8700232faf8090003c94f84dd428c906ebaf5324b6b27dc3c008913108f5800fa971d3238a3241be5aa48b6b27dc3c008913108f5800fa971d3238a3241be5a94c92e081631400214cb6b51b0040df89c36e28c90708f8912e081631400214cb6b51b0040df89c36e28c90708f85324b9c218e68008118a6a850010d1b99cfe4a3241c6ae644dff4d66c00080e79f94bc010df1add008a3241c6ae54c92d1cb412500244d086a720045d99d043128c9070286912d1cb412500244d086a720045d99d043128c90702865324b0cab004c009e324586cc012297eb66f4a3241bd36e44b0cab004c009e324586cc012297eb66f4a3241bd36d4c92da4d2c0d0023234250c7004bbb842e2928c9071fa491378671df800231440c6de004bfe3272dc28c9071fa45324b551717b80091ac677d64013c430b744ca3241c807a44dd036bbbc00916c88423c013d5ff0439ca3241c80794c92adc6d7ea002dc5ca4f200052abd2f3d628c906ec4d912adc6d7ea002dc5ca4f200052abd2f3d628c906ec4d5324ae01ffc680090e39ffba8012e53867cc0a3287c416644d1be55cbc0090b134ff88012f2fdcfe1ca3287c41654c92a77a16c900281c0fccfb004ec00946c728ca1efe129032654236d002810acf276004ef037f8d528ca1efe125324a2fb9323c00be7b4d13e80148c8d953aca3287b739240a2fb9323c00be7b4d13e80148c8d953aca3287b73914c916aebabb60056f4c87c9f009694911f2708ca1eda899b16aebabb60056f4c87c9f009694911f2708ca1eda896a2459c373c04016f1acf32ac0277766558bc23287b5eca6c59c373c04016f1acf32ac0277766558bc23287b5ec9a8918918726e005942c9306200777cd751cf08ca1ee7e69a15e26c3be00777b073408008ec033d0e408ca1eac4499143381b7c008ebfdcf05800a5da71d18c08ca1e8fc06c16a9cabfc00594b73760700a5e893ee7008ca1ee7e66c645e9b7de740172fc7a3ca801c1a1980e44232bc3422660566100fdc01c1a0fa51300219c931f92c232bc2adf25c4fb8358880219c7ff356c0271792186c8232bc23be1ac574342bc00173157e22ec02719b360998232bc34225ad9e38e38e38
def nc8z:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e382dd80ec1b002a8c788a19002abe0ff3a92949b094bd922dd80ec1b002a8c788a19002abe0ff3a92949b094bd5324b79775f8000ab4eab0cb400b06480b950a5262a5f0648b79775f8000ab4eab0cb400b06480b950a5262a5f054c92de12ac6c002a9c2df900002d2d0d88dc29498a9b8c922de12ac6c002a9c2df900002d2d0d88dc29498a9b8c5324b77c247e800a988f7524800b944ec817ca5262a7e6e48b77c247e800a988f7524800b944ec817ca5262a7e6d4c92ddfce0bd002a259ea452002f870cf79e29498aa3f5922ddfce0bd002a259ea452002f870cf79e29498aa3f55324b78d76c7800a7992af1dc00c3403f4998a5262aa28648b78d76c7800a7992af1dc00c3403f4998a5262aa2854c92dea2b40e0029a3fa181f00322dffd66a29498aada8922dea2b40e0029a3fa181f00322dffd66a29498aada85324b7d17223400a579b8b46000ce8b332210a5262acc5248b7d17223400a579b8b46000ce8b332210a5262acc514c92e0213c36002915b2aca6003530a2ccfa29498ab8ef922e0213c36002915b2aca6003530a2ccfa29498ab8ef5324b84f5ebf800a32379556400db67d50ae8a5262afd2648b84f5ebf800a32379556400db67d50ae8a5262afd254c92e2a0423a0028784bdfe20038a18840e529498ac62e922e2a0423a0028784bdfe20038a18840e529498ac62e5324b9132eef800a08d52274800ea29f3df98a5262b36c648b9132eef800a08d52274800ea29f3df98a5262b36c54c92e649e3270027c9dc1c1d003c9862f0b429498ad5e5912e649e3270027c9dc1c1d003c9862f0b429498ad5e55324ba288f5ec009dac6090d000fb3d2e4f8ca5262b7b9244ba288f5ec009dac6090d000fb3d2e4f8ca5262b7b914c92eb595c950027074962b4004133dde09d29498ae8c6912eb595c950027074962b4004133dde09d29498ae8c65324bb9b11bec009a82a521c4010f2dca0184a5262bce6a44bb9b11bec009a82a521c4010f2dca0184a5262bce694c92e76a03ef002861a80dd200469a30c03329498af142912e76a03ef002861a80dd200469a30c03329498af1425324b7dc422f800aa0af23ec00126a2932240a5262bb69a44b7dc422f800aa0af23ec00126a2932240a5262bb6994c92cee37f7100271751f5c20043551dcb60294ab2ea6d912cee37f7100271751f5c20043551dcb60294ab2ea6d5324b8b67b658008d2deb233c011803c058a4a52acc36e644b8b67b658008d2deb233c011803c058a4a52acc36e54c92c3727e42002a3b2c65d10048dcc7500a294ab2e81c902c3727e42002a3b2c65d10048dcc7500a294ab2e81c5324ae39d883400b4e88cc948012ff5f62d7ca52acb820e40ae39d883400b4e88cc948012ff5f62d7ca52acb820d4c92cd5c49ee0028c748dc32004f6de86378294ab30417902cd5c49ee0028c748dc32004f6de86378294ab304175324abe8c61cc00c3359c553c014c99e25b40a52acb845e40abe8c61cc00c3359c553c014c99e25b40a52acb845d4c92bc13c4df002e21b6a52700574706bc4c294ab2f95e902bc13c4df002e21b6a52700574706bc4c294ab2f95e5324a5e7150a400ca18b3cb0c01474fecad58a52e434b5d4f9e38e38e38
def nc8A:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0c0e8c89b800a9de81848000adff272a7ca7283a6d5a48c0e8c89b800a9de81848000adff272a7ca7283a6d594c930294feea002a7ef6e5b0002ca1c5191629ca0e9e8d9230294feea002a7ef6e5b0002ca1c5191629ca0e9e8d5324c0697490c00aa1a5ff11c00b755be4ec8a7283a87e248c0697490c00aa1a5ff11c00b755be4ec8a7283a87e14c9300d93db7002a8eacd7f8002f1c59b46829ca0ea59b92300d93db7002a8eacd7f8002f1c59b46829ca0ea59b5324c00cad7a800aa5d01357400c1e1125ed4a7283aa5ee48c00cad7a800aa5d01357400c1e1125ed4a7283aa5ed4c92ffb0e788002aa0067b5f0031eb25383229ca0ead9f922ffb0e788002aa0067b5f0031eb25383229ca0ead9f5324bfd653df000aaa66621d400cddcbe30f8a7283ac82e48bfd653df000aaa66621d400cddcbe30f8a7283ac82d4c92ff2ca053002ab3cc97fd00351ededd5729ca0eb6c7922ff2ca053002ab3cc97fd00351ededd5729ca0eb6c75324bfcbfa30c00aaf9ced10000db94013888a7283aef7248bfcbfa30c00aaf9ced10000db94013888a7283aef714c92ff65b5e1002ac9dd374d0038ccc2079529ca0ec152912ff65b5e1002ac9dd374d0038ccc2079529ca0ec1525324bff4a3d7c00ab57d08df000eb6708beb4a7283b1cd244bff4a3d7c00ab57d08df000eb6708beb4a7283b1cd14c9300720098002ae45f63d6003d1021572829ca0ecd8691300720098002ae45f63d6003d1021572829ca0ecd865324c04f5fbfc00abdf99d7c800fdd26b2e68a7283b511e44c04f5fbfc00abdf99d7c800fdd26b2e68a7283b511d4c93023944d6002b110fee6b00420ca12d7e29ca0edb82913023944d6002b110fee6b00420ca12d7e29ca0edb825324c0d9c8f9400acc2334aac01137a0f8928a7283b8d0e44c0d9c8f9400acc2334aac01137a0f8928a7283b8d0d4c92fbd01ca70025ad13e91b003ea184875f29cb46eb98942fbd01ca70025ad13e91b003ea184875f29cb46eb985f24bf6df34dc0096246ae398010432d88204a72d1bd23e50bf6df34dc0096246ae398010432d88204a72d1bd23d7c92ffdae42d0025675050f30043ab40cfa229cb46fe3a932ffdae42d0025675050f30043ab40cfa229cb46fe3a5f24c09089140009520820668011a0d5aad40a72d1c22b24cc09089140009520820668011a0d5aad40a72d1c22b17c92fd0dc4cd0026b68f1e2b00499aa8743729cb47089b932fd0dc4cd0026b68f1e2b00499aa8743729cb47089b5f24bd682af1400a2fa4b34500133e92b9628a72d1c15924cbd682af1400a2fa4b34500133e92b9628a72d1c15917c92e901b51c0026adb6cb1b004840b4ce0a29cc310090932e901b51c0026adb6cb1b004840b4ce0a29cc3100905f278e38e38e38
def nc8B:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e3832d90650e00299ea52551002a09b162b22a4a929e409532d90650e00299ea52551002a09b162b22a4a929e405f24caf59b8e000a74d1e317000aca871eddca92a4a83de54caf59b8e000a74d1e317000aca871eddca92a4a83dd7c932a3775fa002a0a382fd5002c5c4c48532a4a92a3d79532a3775fa002a0a382fd5002c5c4c48532a4a92a3d75f24ca2cab89000a90ed26b9400b6875dca54a92a4a9b8e54ca2cab89000a90ed26b9400b6875dca54a92a4a9b8d7c93274c070b002a8051c4a9002efc8467672a4a92aa1d953274c070b002a8051c4a9002efc8467672a4a92aa1d5f24c981d22e800aaff172d7800c1b941d2c0a92a4ab62e54c981d22e800aaff172d7800c1b941d2c0a92a4ab62d7c9324e108d9002b02a5600d0031f978ae452a4a92b13095324e108d9002b02a5600d0031f978ae452a4a92b1305f24c8f7cdf1000ad24b2de3800ce820bfd78a92a4ad44654c8f7cdf1000ad24b2de3800ce820bfd78a92a4ad4457c9323053814002b93867876003566498cfe2a4a92b93494323053814002b93867876003566498cfe2a4a92b9345f24c893d87e400af8a09a5f800dd3826af20a92a4af67650c893d87e400af8a09a5f800dd3826af20a92a4af6757c9321b592d1002c398c318d00395b738dca2a4a92c24594321b592d1002c398c318d00395b738dca2a4a92c2455f24c84e3743c00b266b8793c00ee4af75fa0a92a4b1cc250c84e3743c00b266b8793c00ee4af75fa0a92a4b1cc17c9320d800bc002d042a7693003df8c101fa2a4a92cc6294320d800bc002d042a7693003df8c101fa2a4a92cc625f24c5e2e7a38009eb13ec22000e186d91cfca92f6b478250c5e2e7a38009eb13ec22000e186d91cfca92f6b47817c9317b6cd4d0027d3790b30003a6de490ea2a4bdad7b068e4c600e62a800a002fc83a800f28bf6cd94a92f6b7765a79318708e160028353553ff003f05a4ce282a4bdae46069e4c641242a000a1c5c3625801066cb6725ca92f6bad39a79319bde64d0028b64dd517004469bfb87e2a4bdaf2ac9c319bde64d0028b64dd517004469bfb87e2a4bdaf2ac6a24c6a7b9db000a4150c18d4011de1fc4f5ca92f6bea0670c6a7b9db000a4150c18d4011de1fc4f5ca92f6bea05a8930ea84d1e0026acf3d9b20042dd56e1722a4cd0f6e99c30ea84d1e0026acf3d9b20042dd56e1722a4cd0f6e96a278e38e38e38
def nc8C:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0d6cc8dd1000a1520acb4800a308b0f89cab2c5a8de59f9358f39bbd0028a834feee0029e1907f5c2acb16a5e367e4d5b34a8dc00a3feef9bd000ac4b60d960ab2c5aa1c19f9354c0ad8400295b86c73f002c579fbf262acb16ab2267e4d4b35bc9000a6ee91329400b6c6d6577cab2c5ab7f59f9350f7875c002a20f1aacd002f23200ed62acb16b10267e4d3cf879cc00aa2de54b4000c2b899dd94ab2c5ad0d99f934da77a3c002afba412b20032555af31a2acb16b79d67e4d309b113000add117d98400d06e9cdbe8ab2c5aecc59f934ab68268002bf760b07a00360458f5782acb16bef067e4d2573efe800b218da660800e04cdc0df4ab2c5b0b71a3934814b5de002d21c944fc003a4c91fb302acb16c6f968e4cf8140480009f2c54d08000d324f49a4cab31bb2d29a3933d3c06010028215429a60036aa34454c2acc6ecfd168e4cf2263c9000a201106fe800e2befbb084ab31bb5245a3933becb9a60028e8c63337003adde58df02acc6ed98e68e4ceda3f05400a56fa77cf800f4e5187a8cab31bb7b31a3933afd52800029daf4afb1003fc7303e442acc6ee44f69e4ceaab6a7000a99da7232c010a371ddc18ab31bba86da79336a64958002657c03642003e12f9346d2acd70f03569e78e38e38e38
def nc8D:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e10aee7d6c0005dc786b8d80073746114c8ad2e6bdb81b79425284d1d0017f279381b001d80df40af2b4b9af6186de507a5743d80061e79ba8700078b5668954ad2e6bd541b79418027d3f001908b15367001ee332eb742b4b9af4886de5045b9379400667db02ebc007e8c9d9fb0ad2e6bcf01b7940ad93eb5001a3eba2e1100206e0721f32b4b9af2f86de5011043158006b9d4015d4008512e01a48ad2e6bc8c1b793fdaa318e001b99f576ea00222839428b2b4b9af1686de4fdc49a6e000715e21acfc008c6697c03cad2e6bc281b793f079b02c001d2100023a00241a3973992b4b9aefd86de4fa78000980077ddc06b200094ad4fbe6cad2e6bbc41b793e3431b2a001edc0d73fe00264e7f77b82b4b9aee486de4f729dc1e0007f40c9ae4c009e15da4368ad2e6bb601b793d60ac02f0020d5658c690028d22bccd82b4b9aecb86de4f3db413fc0087b57cd4e000a8db46fa44ad2e6bafc1b793c8cc047b00231a13856b002bb5e6fa412b4b9aeb286de4f08b09070009176e6d0b800b5490285bcad2e6ba981b793b14f711a0020dec3cd40002904a8c0322b4d02e9986de4eac7aef000087b22d89a400a978dd5974ad340ba341b793a4eb158800230dabbe3b002bd095652b2b4d02e8086de4e7ae327fc0091109b914000b5795e60fcad340b9d01b7939885acb400259244abf8002f0a6c4e002b4d02e6786de4e493e54b4009bea82424000c360b4b150ad340b96c1b7938c1ac87f0028803618410032cb7021fe2b4d02e4e86de4e071280900096f0b1c7d400bd87e627fcad38439081b79e38e38e38e38
def nc8E:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e11967b46600059d8f335b8006e0e586548af307bf2f1b7945ed2ea2a0016f16f0db0001c1f720a202bcc1efbf46de51600fc390005dcc5fd02c00730de9b730af307becb1b794513681240017fbb540a3001d704e921a2bcc1efa646de5129a11d0c00622f42a67800789a73a570af307be671b79443993f7b001924016e1b001ee72542622bcc1ef8d46de50f32597ac006713be2e58007ecaf1a48caf307be031b79435f8b698001a6f5418cb00208a4d10dc2bcc1ef7446de50bc9cb5b8006c8ff26dd40085bb6f33dcaf307bd9f1b7942854c63d001be3cdd1090022618a981d2bcc1ef5b46de508605f2e40072bf1710a8008d8e6f2130af307bd3b1b7941aab06b1001d890124ff00247678541a2bcc1ef4246de504f57b10c0079c2fc202800966ed45000af307bcd71b7940cffe1ee001f6864dc7c0026d517a5d62bcc1ef2946de5018a38bb40081c6189a1400a09280747caf307bc731b793ff50ea5600218debcbb900298c9231d32bcc1ef1046de4fe1d6cb74008afe6bd91400ac3df98a44af307bc0f1b793e771a89b001f46346a550026cd80e53c2bcd96ef746de4f842b044000810ac7d00400a03b03fa34af365bbab1b793daa323d2002150de33fd00296687f6962bcd96ede46de4f50eb35480089ca0edda800ab5c7c12d0af365bb471b793cdcf88320023a9a98226002c631cc1fa2bcd96ec546de4f1d96d45c0093e278322400b835cd9410af365bae31b793c0fb1d770026620468e9002fd980c2a02bcd96eac46de4eda58670c008eaa5e107800b20d5f7264af3ac3a7f1b79e38e38e38e38
def nc8F:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e1283bd0ce40056374572e000691948b580b1328c0a61b79499e72709001603eec4d2001adacf2a0c2c4ca301d06de524b79638c005a00ab4998006ddbf4da74b1328c0421b7948bd4d58c001702fa178e001c1b6f382e2c4ca300406de52132a66d4005e3373ff840073231baf60b1328bfde1b7947dbfa1fb00181e610d77001d7fb681fe2c4ca2feb06de51dacfab940062e08742c4007904080a7cb1328bf7a1b7946fa770e300195acb61f1001f0d8242eb2c4ca2fd206de51a268c13400681c722f3c007f989e7becb1328bf161b794618c2566001abde890440020cbfc65c22c4ca2fb906de5169f53150006e006ad5c8008700a499a4b1328beb21b794536da129001c4eb9a66a0022c3f8f22c2c4ca2fa006de5131747f580074aba94174008f6375071cb1328be4e1b794454bc437001e15f64c1c0025007592c02c4ca2f8706de50f8dcee7c007c453d88440098f25116f4b1328bdea1b79437241f8f00201e97227b00278f4833e72c4ca2f6e06de509654d9780073bc7ff35c008eb5426404b138abd861b7941ef6c595001dcd05a6a40024c5d3ebf42c4e2af5506de50615ed66c007ae6c634d80097c42a9c40b138abd221b79411b80365001fb68f946f002730c231712c4e2af3c06de502c5eaf5c008314e5a0dc00a21c089cbcb138abcbe1b79404746e0d0021e77daf320029f61570f42c4e2af2306de4ff74b0c38008c7da5bd3800ae02595768b138abc5a1b793f73068e100246f51f57a002d297aba8a2c4e2af0a06de4fb326071400871478919000a79caafe3cb13d43bf61b79e38e38e38e38
def nc8G:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e1376f5d3780052d96ee7b00064879371acb3349c21d1b794d676fdfa001527af1b120019af827e8e2ccd2707ac6de533cbf982400567b388dd000691178ee98b3349c1b91b794c7e82a2d00161c264fd0001ae1011bcc2ccd27061c6de53027f1dcc005a80be1148006e1804f5acb3349c1551b794b956bad900172b6d4c27001c340367f12ccd27048c6de52c834051c005ef9c37aac0073aef5bf20b3349c0f11b794aac29792001859da3dd1001dadf7c26d2ccd2702fc6de528ddde9f40063f9686f140079ee3f2824b3349c08d1b7949c2ba6b50019acb47a39001f557b1ded2ccd27016c6de52537c633c0069970d17740080f32b1ab0b3349c0291b7948d91cd4d001b2a78acfc002132ae59522ccd26ffdc6de52190f0268006fef8d06300088e1e3f774b3349bfc51b7947ef4ef07001cdb32194a00234fa69b582ccd26fe4c6de51de95533c007726e3867c0091e7849de8b3349bf611b794659a0b61001adb11db3a0020eba069f12ccebefcbc6de517b071c8c006e7cd0e3000087883b98dcb33afbefd1b79457e6ac49001c6fc920b80022e825ed562ccebefb2c6de51443548b4007537ce6034008ffd524824b33afbe991b7944a3368d1001e3afad0af002529371c082ccebef99c6de510d63b608007ce137d51000999e71c830b33afbe351b7943c7ddd7d0020478ad1860027bc8e585b2ccebef80c6de50d688d7a80085aa13ca3800a4a96a12c8b33afbdd11b7942afa6535001f03dc356200263ec6d26a2ccff0f67c6de78e38e38e38e38
def nc8H:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e147041536c004fb7d2486c00604dc26a6cb536ac3941b7951489338b00145ac241f200189aa218f72d4dab0d886de543406081c0053343a08400064a29eda6cb536ac3301b79505793dc60015453fbe590019be00ef8a2d4dab0bf86de53f7c190c400570f174cf000696ce46320b536ac2cc1b794f666f29e0016491c03d9001b00e99f752d4dab0a686de53bb739958005b5724966c006ebeea24b8b536ac2681b794e7523c8e00176a624d28001c686580852d4dab08d86de537f1bc9b000601e2ec8d80074aedca074b536ac2041b794d83b05020018adfb97c1001dfa9281e42d4dab07486de5342b9c544006579ec7f10007b57c95dd4b536ac1a01b794c9213446001a19eb1240001fbeeeaaf22d4dab05b86de53064d2aec006b85129f040082daf92a18b536ac13c1b794ba04b173001bb59f625c0021bebd90c62d4dab04286de52c9d5947c007260cfb95c008b61c95dc0b536ac0d81b794a078e4440019ae68061b001f539f32bd2d4f5302986de52658f968400699cf81dbc0080ea1a5194b53d4c0741b794924e6e95001b2b90691600212fcbf5122d4f5301086de522ce1f3b8006ff199fc700088d2e54e64b53d4c0101b79484220e6b001cdae69b8900234abf92b02d4f52ff786de51f42c82f00077216a6dac0091cdf0c124b53d4bfac1b79475f3b183001ec63507350025b0bfc56f2d4f52fde86de51bb6ef94c007f586052c4009c125a9d68b53d4bf481b794644e55b3001d7ac74f70002429c16ecd2d5090fc586de78e38e38e38e38
def nc8I:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e156fd99d60004ccbfa4530005c621d801cb738bc50b22395542c210800139b859855001799b58a942dce2f136488e5531856c9c0050250d150c00608556f8a4b738bc4a7223954496138100147c975cbb0018afde97102dce2f11d488e54f3291f440053d7aa95fc006517477690b738bc4432239534fdf5c7001575aff6210019e3bdd5262dce2f104488e54b4c46c100057f195a268006a28fae674b738bc3df223952563b51900168a95ba0e001b3a0074a62dce2f0eb488e547660d818005c8366db90006fcf01d2d8b738bc37b2239515c9b1750017bfda7b13001cb850377c2dce2f0d2488e5437ea68580061a14c82640076225ec9a4b738bc31722395062aed3c00191b13472c001e65984b052dce2f0b9488e53f96aa0a4006764079610007d41c17e18b738bc2b322394f689c80e001aa3205c8700204a5f25042dce2f0a0488e54115ba118005fc68bcbf000683ff8aadcb73f9c24f22132f12c9600068401330dc007436332c8cb73f9bcd7223a4fcfbd6600018963f88a8001ac4f03c512dcfe70874884c479fc17001ac4f73cef001dda0dcd592dcfe6f29488e93d6810e000065128f52ec006e128e3850b73f9c1eb2212f4b20b14006e12aae574007acae3d794b73f9bc73223a4ee442d650019fda5dbc1001c5003a9db2dcfe706e4884b5e122ce001c500b30b3001f989974e72dcfe6f10488e939b9e4700006b08ceac200074a05a42c0b73f9c1872212ba55ad500074a079c7700082335f4240b73f9bc0f223a4df881d81001b93574481001e0e00f94e2dcfe70554884a746ee0d001e0e09312a002190bf7a3a2dcfe6ef746ee9326fe30380071c932741800825b7effc4b73f9c12322124941d7fc00825b11b074008a96c9ea7cb73f9b8bd1bba4c2661a94001d603b52340021ab2ffe0f2dcfe703c48848b076b330021ab137f2c0023cd6fb6582dcfe6e22c6ee92ec27465400797aaf9734008b4ac3389cb73f9c0bf22120ef834bc008b4a4c43a8009426e8fdfcb73f9b8591bba4b0750fa0001c0eff840d002031206cbf2dd131023488479d27e1b00203106bf1900223fd22e962dd130e09c6eeb8e38e38e38e38
def nc8J:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e160a6d37380040f2cd2070004387aa9838b94744682227957b5a6e2200108067abfd00115ef4e5eb2e51d1194089e55aa388a64003e24cc1d4c003e24cc1d4cb94e6461e2279563a9d431000ff35d60a8000ff35d60a82e539917b089e557315add800418a4a88bc00418a4a88bcb94e645ba2279555e0e8020010aca6677d0010cb3daf132e5399162089e553bf125b00043c45e45a000451497e6a0b94e645561c39548178f4a0011383c1c1f0011c5269cf02e5399149070e5504cae4c0004608ecb11c00492eaaa65cb94e644f21c3953a4dc6b00011cf3f1a0d0012d926c5992e5399130070e55003268e80045a16b72240045a16b7224b953bc48e1c395394fa83f0011b1296ae30011dfb0c6e42e54ef117070e54f27eb938006385592a2c00780b160700b93acc42a1c3953489dffe0019a1e0a9d4001eefa6655b2e4eb30fe070e550c39b618005bd52bb8000063c64bc1a8b941ec3c6225426531cd80063c662662c006eeee614c4b941ebe4e1bba53b6fff6b001790f5496500199c5219112e507b0e508950207a20500199c580083001c7c1b728a2e507af8706ee94cf4e04900060d6c411c800694412a010b941ec3622253e9e8dac40069442b1a5800751ed84c00b941ebdea1bba52c36925e0018e440b146001b1080453e2e507b0cc0894f2ea0c49001b1086b8e4001e1f7ab9da2e507af6e06ee949264c49c006675f1c6c0006f6ec921b4b941ec2fe2253ad7045f4006f6ee3b2ec007c11d47de0b941ebd861cba51cfb5b80001a6254404d001cb3a2494b2e507b0b30704e3cdccb5001cb3a944b1001ff7cf326a2e507af55072e941adcde84006ccf930f38007c4626e49cb941ec29a1c1339649d88007c45c9f2b80083eb1f03b8b941eba341c7a4ff1a745d001c1339abf5002013ffd9a92e507b09a0704c6cda89e002013e78dda00220eed49232e507ae80871e93ddfe8e04007406cb62d80084a002a7e8b941ec2361c12fd07963000849f9d5d68008cd74fa8c4b941eb9d01bfae38e38e38e38e38
def nc8K:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e301eee6764001a980f3f4c001a980f3f4d4c7584baf1df9bf9cd39850006cb335d100006cb335d10531d612df477e6faf8eafbc001bc775272c001bc775272d4c7584b4b1df9bddfa06eb00071a165e9f00071a165e9f531d612c6477e6f402d8808001d0fd35c50001d0fd35c514c7584ae71df9bc2218d9900076f906de000076f906de0531d612ad477e6ed0de831c001e740aa7ec001e740aa7ed4c7584a831df9ba648b4610007cc66d6da0007cc66d6da531d61294477e6e617a5898001ff7695d10001ff7695d114c7584a1f1df9b8a6f788c0008317cad180008317cad18531d6127b477e6df2149e0800219dbf336800219dbf33694c75849bb1df9b6e9abc4a00089fd845b800089fd845b8531d61262477e6d82ad47f000236b76262c00236b76262d4c75849571df9b52c0b1bf0009188d0a920009188d0a92531d61249477e6e20afb31c0024f4f0bb0000255056f7654c75848f31debc52eef100025504ad3300025504ad3314c7583fc51bbab7a399383000963653431000997d0f8cb531d61230477ae36cbb14000997cdd281000997cdd281531d60fe4c6eeadb12f493000262c2bed4000277b9b07c94c758488f1deb5636b8e800277b8de1c000277b8de1c14c7583f611bbab7c6a82360009928e9a020009c622e9ea531e01217476ac7a98d1c000a298df559000a298df559531d60fcbc72eadb9fc44c80026edc5400800283cb830f54c780482b1dab5b09184000283caac44000283caac4414c7803efd1cbab7e7cbb600009c35d3eca0009f60c1656531ea11fe476ac8e4590a000a5be9c5d0000a5be9c5d0531e00fb2c72ead46d3c4740027b648c3480028fcf3d5194c7a847c71daaec2779e00028fcbd1da40028fcbd1da54c7a83bab1c7ab7b91ab15000a1964c2b9000a91a824e0531ea11e548db05a5f9aa000a91a6fe25000a91a6fe25531ea1036075aad2e3279000a8e079aef000a8e079aef531ea0ede471eed1164f1cc002a751339d8002d772793a14c758476322ee1a3493b80026cfcc5dbc0026cfcc5dbd4c820429a22ab976e8574002b8dbb8e5c002b8dbb8e5d4c7a83ecb1d2a7d4a0b10002b83e17a28002b83e17a294c7a83b471cfce38e38e38e38e38
def nc8L:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e3189954fec0018c833db800018c833db814c7584e589df9c5466729e00065438a6c200065438a6c2531d61389a77e71198a5cec0019dee843980019dee843994c7584df49df9c38638c4200069ca396bc00069ca396bc531d61370a77e70a97e1e08001b0c23bde0001b0c23bde14c7584d909df9c1c6051ce0006eaff1c150006eaff1c15531d61357a77e7039708a38001c52728720001c527287214c7584d2c9df9c005cc0f300073ff99b5f00073ff99b5f531d6133ea77e6fc961981c001db4bfb19c001db4bfb19d4c7584cc89df9be458d75000079c5b484e00079c5b484e531d61325a77e6f59513e00001f366620ac001f366620ad4c7584c649df9bc854926b0008010abaae0008010abaae531d6130ca77e6ee93f71cc0020db45ba000020db45ba014c7584c009df9bac4fefb300086f12ca2b00086f12ca2b531d612f3a77e6f878293680022a797eac00022a797eac14c7584b9c9ded00d5a0c80022921884640022921884654c758413c1bbabd3d979d50008d95ada630008e20f8505531d612daa77b3241412d0008e20aec0d0008e20aec0d531d6104286eeaf174895500023f7e8af5400248a3cf89d4c7584b389dec9134439000248a29d5d800248a29d5d94c75840d81bbabd7001d65000903a4712f000909373e59531e012c1a7bb1658d73700096637602a00096637602a531d6102986eeaf23ec00cc0024a5498de400252d372e894c7804ad49eec998d876400252d23b17c00252d23b17d4c78040741cbabda06b46600092f5989a4000931a5c862531ea12a8a7bb18703096000990a5271e000990a5271e531e01010872eaeb416c13c002558a2fe580025cec435514c7a84a709eec2e04b20c0025ce8a420c0025ce8a420d4c7a83d221c7ab9f0587d900097e75089d0009babe9375531ea128fa7aafd8fd6e00009baaf861b0009baaf861b531ea0f3c071eaf242bcc2c0026a13bd9a8002822d24e7d4c7a84a0ca3ad207af3c4002822c7bf98002822c7bf994c7a8421d1e6bbe79fbf80028155774f00028155774f14c7a83cbe1e3be38e38e38e38e38
def nc8M:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e32cb8ab85c001721370c74001721370c754c7584fcf9df9ca4ca5f430005e7c0fe2e0005e7c0fe2e531d613e7677e725adb960c001821a58ed4001821a58ed54c7584f6b9df9c889e755400062a5756b200062a5756b2531d613ce677e71ea2b64440019367115040019367115054c7584f079df9c6c772b050006724ad5d80006724ad5d8531d613b5677e71797a1bbc001a61dbe05c001a61dbe05d4c7584ea39df9c504ab4fa0006c036011b0006c036011b531d6139c677e7108c7b4f4001ba67afe98001ba67afe994c7584e3f9df9c341df668000714c9b4d4000714c9b4d4531d61383677e7098142828001d07448400001d074484014c7584ddb9df9c17f0ed53000770d134ef000770d134ef531d6136a677e70275f6d48001e87a1286c001e87a1286d4c7584d779df9bfbc397ad0007d536f26e0007d536f26e531d61351677e70c4bcff0400202b45aeac00202b45aead4c7584d139dee3d83cba4002017d43564002017d435654c75842b31bbac23147ce7000842faf126000842faf126531d61338677b8157a25100083df6b62300083df6b623531d610a046eeb053e65c540021f73807bc0021f73807bd4c7584caf9dedcd392b800021e27fa1c40021e27fa1c54c758424f1bbac2721cd080008640c968e0008640c968e531e0131f67bb6544ec7d0008b61cc19a0008b61cc19a531d6108746eeafe320922400239dfe2ecc0023da860ec54c7584c4b9eedd924131400226ba4b5c400226ba4b5c54c78041eb1bbac2b0dabd00008862650ee0008862650ee531ea130667bb68408b000008d9c1623d0008d9c1623d531e0106e472eaff36f0b4800244473090800246ed83a454c7804be79eede49823b80022f916f3bc0022f916f3bd4c7a84187233ac0ee493dc0009040510f90009040510f9531ea12ed67cb6b192e990008fe85db350008fe85db35531ea105548ceb8e38e38e38e38e38
def nc8N:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e340e6cd97c0015a003c1940015a003c1954c75851469df9cf5733f4800058500b4d400058500b4d4531d61445277e739d1952b800168c63335000168c6333514c75850e29df9cd91e42100005c257c40f0005c257c40f531d6142c277e732bc4f0e000178b34964800178b3496494c758507e9df9cbcc90d5d0006048984b80006048984b8531d61413277e72ba833fcc00189e7a2ce400189e7a2ce54c758501a9df9ca0739fb900064c1f2f6700064c1f2f67531d613fa277e72492d13c80019c87e63d80019c87e63d94c7584fb69df9c8422db07000699b57744000699b57744531d613e1277e71d7d5fad4001b0bdfdf24001b0bdfdf254c7584f529df9c67ccf63e0006edfff64d0006edfff64d531d613c8277e71667dee90001c6ba0b644001c6ba0b6454c7584eee9df9c4b76d3ce000749cd407d000749cd407d531d613af277e7202d96a2c001deb03ad80001deb03ad814c7584e8a9def7b395ca4001dd962a668001dd962a6694c758442a1bbac728cad490007adfe3eb70007adfe3eb7531d61396277bd0afdb5e0007a972928b0007a972928b531d610fe06eeb191786db0001f8e7176e8001f8e7176e94c7584e269def0a456ad4001f7bae02dc001f7bae02dd4c75843c61bbac778316560007c9c1c1920007c9c1c192531e0137d27bbb46dcd2a000816e9fc73000816e9fc73531d610e506eeb1a559c6b40020019d84e80020019d84e94c7804dc29eef19ccbc64001feea396d4001feea396d54c78043621bbac7c56b17d0007e65b5c480007e65b5c48531ea136427bbb8556a5b000834bcfcc1000834bcfcc1531e010cc06eeb1b8af435000207846001c00207846001d4c7a84d5e9eef28d8443c002065138f08002065138f094c7a842fe233ac6005b1420008586cf4000008586cf400531ea134b27cbbc13c775000853781d77000853781d77531ea10b308ceb8e38e38e38e38e38
def nc8O:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e338a7e730c001815498f84001815498f854c758512d9df9cd462b72c000629b12578000629b12578531d6143ee77e73188387a400193e4985f000193e4985f14c75850c99df9cb7e3e4150006770c170f0006770c170f531d61425e77e72a69b66fc001a80d758fc001a80d758fd4c75850659df9c9b64e0290006cb28ec780006cb28ec78531d6140ce77e7341ff37e8001bdfd38408001bdfd384094c75850019df0b9f63210001bcfcdf0d4001bcfcdf0d54c75845a11bbacc2425996000726cdc9f2000726cdc9f2531d613f3e77c2049e555000722acd1c9000722acd1c9531d6115bc6eeb2d0001174001d5f1f6618001d5f1f66194c7584f9d9df04844cbdc001d4e170518001d4e1705194c758453d1bbacc8244ec100073dff199300073dff1993531e013dae7bc03dd8554000786a01f8e000786a01f8e531d61142c6eeb2e78f04f4001dbf282ebc001dbf282ebd4c7804f399ef05b877210001dadf5e8ac001dadf5e8ad4c78044d91bbaccde221ba000755df445c000755df445c531ea13c1e7bc08aecbed00079f736b2400079f736b24531e01129c6eeb2fe8cc798001e22080bfc001e22080bfd4c7a84ed59eefe9daa394001f576c4f58001f576c4f594c78044751bbacb16908e60007bd7e68dc0007bd7e68dc531ea13a8e7cc0d559d6f0007b90357a20007b90357a2531ea1110c8ceb8e38e38e38e38e38
def nc8P:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e340f7e62cc001b62aadf48001b62aadf494c75851149df1875f6ae4001b532bbfb4001b532bbfb54c75846b41c3ad1900ee670006bf15cfaf0006bf15cfaf531e01438a7cc538f05390007038771df0007038771df531d611a086eeb42ac4d454001bb235fab0001bb235fab14c78050b09f319e5412dc001ba2975044001ba29750454c78046501bbad1fab724f0006d2e578990006d2e57899531ea141fa7cc594798720007180d9c7c0007180d9c7c531e0118786eeb44574e1ec001c04174cc4001c04174cc54c7a8504c9f312bfcee84001d268f89d0001d268f89d14c78045ec1bbae38e38e38e38e38e38
def nc8Q:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e008ede879d21c6ebbf05d95da9a8578188011180b5900390218d272e4f4de74aec745d3649c658100044102a0800e407d7ad7e95c4c2ac580658e141acabb60010f009aac03901d2b3b735fdf5b838f876a5efb333d28004370234e00e406bca5355a74f4eb3453dc73bd357bae0010c807fc4039018b3a4f67509227eb9ee79dbd02c95050042d01c9500e4059b187aa063ff0ce6c4e0a39789ffb08010a0064e0039e38e38e38e38
def nc8R:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e3803499d5d408fa3df64da00b809464a7c800c550339000e40cb37fa28246613be26e82f4425e3fcd0031400ce40039030f8382c09358f527cb30c1dae078c7100c4b0339000e40bc656940253756e10a403194dc1e73fc031180ce4003902d2f31470961893cbe4d0ca5cd8156f500c410339000e40ace4073025c049f2d9f433773278bbf8030f00ce4003902934b5a809793fad5c4f0d0c0d8193c100c370339000e409c8380ec25f887bd4c6034c50ef1e318030c80ce40039024fb08bc0981e59aa7d90d5189a1579800c2d0339000e408afc7fd826318b8af4b835e0aaf0afd0030a00ce4003902069ea2d09ada4753ca10dbca96d59b300c230339001e409e299d04225da0eef49c3c464e0553480307810d0007901ba48bf70a8ec4d5d7c60f66bd19877700c19035cd01e405c528f583869cee396f846a39892e32c030500a16807901348a2bb16287f9f1ad616525da56d9e00c1081ae701e78e38
def nc8S:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e012835a3c40e87f8ed6bc4149bf079cdf80519011170039047eccda103a5334ce7a0053ce71d4e5b0145f0445c00e41170d84380e9bdeeab6041543e07f8a34051681117003904390658003a7425150bf056300c5e104014550445c00e41054bfee40e984c33aadc15cb76110b500514011170039056e0817602a2ed32856405a571b4ea2d0144b0659002e417da189dc08ac9ed1868817459f185b000511820b700f905c185a73022bc42a481105e100f902b901441082dc03e41290b2e2c0b57f53cdfd817133d163580050f016f300b903557b3440393442164b105aca17c726e014370445c00e40caf7eff40e554abcca141704f5508a00050c8111700390300d197003a05f3d8efc05e459bbbe5a0142d0445c00e40b50447d40ee9fa8a8958187e5dd8e31c050a011170039e38e00fe5e93ac0d10d922d75427f7e3cf4d540506e22e240f9030fe5fe004e0d45d9b430a714010bd890141b855bf01e40c079bb7815b8ef80457c2f54de2055d80506e156f80b902f3aa5960629e84efeff0dacf5edd8090141b855be02e78
def nc8T:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38061f9ac8701fe12d937db030fb580ec5f01c730567b01e425237c2e404890db6a0e00cb735b4cd44071b8290400f9091439f8c0122af99ad790337d1e1cd9201c690a41003e4237976d34048b45512a100d044fdadb7407190290400f908a7338d00122b6de33930349b2233a1801c5f0a41003e421ba87a100489788827340d468df042e007168290400f906582e7e4010092f580de0344a8a31bee01c550c35005e4264491d84035d40489e6c0de19e6aab08071403b150179097aa513000d084f87719038537dfea9401c4b0f6a806e423a037384036c91bf30680e2d7190bca4071183a1b0179073a1c113012227a0f0a3037f03cd32d701c410a41004e41bd819ad80493661b647c0e446fe328d4070f02904013906af3d7ab012a204f2e1a03ab750432ba01c370a41004e419959e69804cd246180600f48868c63dc070c829040139061815ed1014266ca319c040bebcc1b1401c2d0a41004e41725208e4056e2eda03e011975bec6db8070a029040139e38e38e38e38
def nc8U:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e380eca795da007bcee23b7b022be34e13fc0247d1323a14e439afc586401f4b2cb9aec08c578753070091e04bb144f90e0c913d7007e7b3b7b4902367ba131b90247312b4c12e436b1410fc01ff03e00c4008ed5e1aa21c091b849f404790d4b1dc180080ff5de030023ffa525fa0024691245110e433a36da800208f11272580911f47ea6b009190483343f90c860665f00837ad0496402491e0b5c630245f11d5e0ee43086312ac0213678f4a4809386cd1b6b409168467603790bbb7d3ad00866ffc5f530253e765f03502455116420ce42d4fdd75402216f03196c096c85b3e9080914044a9c2f90aead0b7c008aceb347bc02649ef406820244b10f060ae429ff799400238329e9c8809c5e2ba27200911842d7c2790a12e3b4b00926fc3fcad02830e1b2d5a02441107b008e4268ea4c6c0261c662e8c40a6d31d2fad4090f040fe81f9e38e38e38e38e38e38
def nc8V:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e02c914de6001d1fcde15640614016667a80b2303f7a05390aeafad4f00746e72660b01880310185002c870fde812e42ac3bf46401d1444c868c062b795aa1b40b2083f7a04390a7633648007429e9e1f6018d9b0cd22f02c7d0fde80ee4392b0cb9801cad22f3050065e50cf96f00b1e03f7a03790e01464a40072759630f4019a9240100d02c730fde80ce436d90ba8c01c8f1bd61dc0676c14c22380b1b83f7a03390ebce0170006077862c5301a48a1f40bf02c69132a41ae4399b2220c0181e812e26406a222df9b300b1904ca906b90e0ea50fe0060a41e977e01ad4b94865302c5f132a41ae431e317a7801ca2658ee8006bd0532e1400b1683f7a02790c245fd80007352c7fe1201b691cce47302c550fde809e42f368951401d292d9576007002f7ddf440b1403f7a02390b74582d40076ad0efabf01cc666cb82c02c4b0fde808e42c610f59401e6a483bb18077288d76b080b1183f7a02390ab91d725007df41b53c101f23ded44c302c410fde807e42a66067d00214257b30a808477716c4b40b0f03f7a01f90b201726d00858b40cda60242d822710702c371157819e42c2a0fd98025f04b181900a11e20760a40b0c843a906390af21917f00b1f698cab002e30a1ded1b02c2d707a017e429e4d370c02b91f32cffc0b50feb778740b0cbc02245f90a341cea300bdd4d4edb9030ac56fc6fe02c32ef96316e427ba8ccfc03419cbb65f80d2d4810bf3c0b0cbbc8ac5b9069d0add900ec987d23b403772cec9e1b02c32eeada16e42536eddac03a8342339780e79f6f56bb40b0dc38dd457909092aa710105ef20c8cc03fb89a082a502c370dbf615e423103d80404a2f9b13ab811b93a1a2bfc0b0dc3517c579e38
def nc8W:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e380b5c34ed1009b4b14f725012775b83fb40349b0988404e437509e80c011773ce332004ab857ddd680d2585a9dcc3913ef1b7d400456faed6ed013291af6fa403491167812fe44e157e8c801177607d31804d29ab49ef40d2305921cbb9131ac3ba500464af535d90136b85c930f034871618b2de44abcb29fc011aea4b1dc004e3446576940d20857a2cb39124292d8b00472ffba431013b019bfc310347d15b882be447537e440011ebf1af67404f57ad5b2180d1e056204ab911660139a00483fef24640140035dabe2034731557629e443d7773180123a4d22784050c57fca1fc0d1b854998a3910845fa4d0049b5f3b3f30146c4d215550346914f5127e4404588294012acef7fa68052d290510cc0d190530d49b90fa333f2e004bbb6f644a0150f9666f8a0345f14a2125e43cb77b7f0013516193b5405604b6c4a880d16851c9c9390eb5c3f18004f45d9cebc016107f5c66c034551440023e438ee10db001475db8bda005b1b2aa0e840d140503348b90dbef2aa300552a35eec9017b11b717b00344b13d8e21e436af3d1800168c5865a08063fd2b3b5500d1184e8cc8390d97fe8b70061936ceeea01abbe5a0d5703441134921fe4360347d1c01af4378d16c074641c81cf80d0f04b8707b909168815a007cf0bd83ee01f655db83f1034371276f1ee434ade12a8021974e1b9f808cca5d68d400d0d6c823c7790cdd188c4009198e3dc61025b778c566503435b19961de43238f495c027b73cba9400a2abd651a5c0d0d6c4a207390c0d5c7e30099ffde8cef02753c02fb0e0343c30b601ce42f06ecd1802a2123189d00a9db08df4100d0f0c10a47390b75b7d9a00b9e72252b902e2fed39a040343c2fce21be42c484767c02ec1d4a4b3c0b84b198ab080d1043d60c6f90ac763b3a00cfee8123ad032663b87cfb034410ee061be429f02a89403a67a7db9380de9a142e8b00d104399b8579e38
end Aster71.Layers.Front19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 58000000
set_option maxRecDepth 48000
section
namespace Aster71.Layers
open Front19
theorem spot_3_ok:Row nag1 3:=
 auditSound (xs₀:=nag4 false nag1 3 61 nc8Q) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem spot_4_ok:Row nag1 4:=
 auditSound (xs₀:=nag4 false nag1 4 61 nc8R) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem spot_6_ok:Row nag1 6:=
 auditSound (xs₀:=nag4 false nag1 6 61 nc8T) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem spot_7_ok:Row nag1 7:=
 auditSound (xs₀:=nag4 false nag1 7 61 nc8U) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem spot_8_ok:Row nag1 8:=
 auditSound (xs₀:=nag4 false nag1 8 61 nc8V) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem spot_9_ok:Row nag1 9:=
 auditSound (xs₀:=nag4 false nag1 9 61 nc8W) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6c:Row nag1 10:=
 auditSound (xs₀:=nag4 false nag1 10 61 nc8o) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6d:Row nag1 11:=
 auditSound (xs₀:=nag4 false nag1 11 61 nc8p) (by decide+kernel)
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 58000000
set_option maxRecDepth 48000
section
namespace Aster71.Layers
open Front19
theorem nB6e:Row nag1 12:=
 auditSound (xs₀:=nag4 false nag1 12 61 nc8q) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6f:Row nag1 13:=
 auditSound (xs₀:=nag4 false nag1 13 61 nc8r) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6g:Row nag1 14:=
 auditSound (xs₀:=nag4 false nag1 14 61 nc8s) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6h:Row nag1 15:=
 auditSound (xs₀:=nag4 false nag1 15 61 nc8t) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6i:Row nag1 16:=
 auditSound (xs₀:=nag4 false nag1 16 61 nc8u) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6j:Row nag1 17:=
 auditSound (xs₀:=nag4 false nag1 17 61 nc8v) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6k:Row nag1 18:=
 auditSound (xs₀:=nag4 false nag1 18 61 nc8w) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6l:Row nag1 19:=
 auditSound (xs₀:=nag4 false nag1 19 61 nc8x) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6m:Row nag1 20:=
 auditSound (xs₀:=nag4 false nag1 20 61 nc8y) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6n:Row nag1 21:=
 auditSound (xs₀:=nag4 false nag1 21 61 nc8z) (by decide+kernel)
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 58000000
set_option maxRecDepth 48000
section
namespace Aster71.Layers
open Front19
theorem nB6o:Row nag1 22:=
 auditSound (xs₀:=nag4 false nag1 22 61 nc8A) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6p:Row nag1 23:=
 auditSound (xs₀:=nag4 false nag1 23 61 nc8B) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6q:Row nag1 24:=
 auditSound (xs₀:=nag4 false nag1 24 61 nc8C) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6r:Row nag1 25:=
 auditSound (xs₀:=nag4 false nag1 25 61 nc8D) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6s:Row nag1 26:=
 auditSound (xs₀:=nag4 false nag1 26 61 nc8E) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6t:Row nag1 27:=
 auditSound (xs₀:=nag4 false nag1 27 61 nc8F) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6u:Row nag1 28:=
 auditSound (xs₀:=nag4 false nag1 28 61 nc8G) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6v:Row nag1 29:=
 auditSound (xs₀:=nag4 false nag1 29 61 nc8H) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6w:Row nag1 30:=
 auditSound (xs₀:=nag4 false nag1 30 61 nc8I) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6x:Row nag1 31:=
 auditSound (xs₀:=nag4 false nag1 31 61 nc8J) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6y:Row nag1 32:=
 auditSound (xs₀:=nag4 false nag1 32 61 nc8K) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6z:Row nag1 33:=
 auditSound (xs₀:=nag4 false nag1 33 61 nc8L) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6A:Row nag1 34:=
 auditSound (xs₀:=nag4 false nag1 34 61 nc8M) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6B:Row nag1 35:=
 auditSound (xs₀:=nag4 false nag1 35 61 nc8N) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6C:Row nag1 36:=
 auditSound (xs₀:=nag4 false nag1 36 61 nc8O) (by decide+kernel)
end Aster71.Layers
end
section
namespace Aster71.Layers
open Front19
theorem nB6D:Row nag1 37:=
 auditSound (xs₀:=nag4 false nag1 37 61 nc8P) (by decide+kernel)
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
set_option Elab.async false
section
noncomputable section
namespace Aster71.Layers
open Road19
universe v
theorem nnY3 : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨177,56,215,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 161 (.d 127 (.d 89 (.q 0xf9efdfb2fe9b10a016ffd9803f537989 0x3a09763e8df2250bb4b11dc0942f3064035630bc7249b13447cc7c85fd521f86920c619 0x553a825dbcc3555d4c4d288ca39d1976813b8f8b6a4cfc9f0624a1ae0042d38b44fc6d9d58e679d0a9b299376f55662b21ee3bda83dd1f468e79ac6b09c876e1c02711 230483) (.d 20 (.q 0xfa9bff64708810a015dd6800414ec189 0xe725da2a85c150ff11285da548ef8c6fb983201ca90cce0c2ec7249b13447cc24923d521fcd1c4c619 0x2a9d412ede61aaaea626944651ce8cbb409dc7c5b5267e4f831250d7002169c5a24e80f057c6dfb5b7679daa70e9937471ee62b2e5bcbda879543467dd9cc4b09d375c00292 257785471310) (.q 0xf9e4f885b49090a013ca8e00467ff989 0x641a6f0cc4e94a37f7480706237ebc93734a989f18df73384038a201ac840338201c904036752019c100ca4806cc08fef509df2d0feeac9df31d100c549368b0fef90e26cc9c67f56719de25971c5bfcee10fe74876a0920c8619 0x2a9d412ede61aaaea626944651ce8cbb409dc7c5b5267e4f831250d7002169c5a27e36cc2874e85363ba8967a330e9937471ee76b2e634bda87967d7469c687c8695dd97d8d636492 257785471310))) (.d 8 (.q 0xdbe7dbb38c2d0bc01a6022007491c989 0x7a189e4897762189d2946f831f2e2750bed91bf08886cd2e85f079a1d4910ec74b5b3365878a207b3903e7820792943e69c2379398cccca1ecca10ce3a201a3110fbc90728e433e420bb32799fd59c670899fc7ce2e1ed07a6213ccee10fe74876e9905c8619 0x11e7fceb52ff4b3c893242994a66b60f0199105df803e708b24319f0058a 257785471310) (.q 0xfb5f64266c6610a014d1cb8031082189 0x1ca44f1f46f81a37da508ef8c6fb984201af900d5a4b79c25bd8e88062a49b44d11f30d11cc40cfe38d079d521fa0920c8619 0x25d8afa23555d4c2b288ca39db6b1cd7c236a4b2e610db0f1a7de13e4b60c42d21fed994399d0af8a71376ecf45ab21d3324283dcef4f7d797bab27c8695dd97d89636410 257860969070))) (.q 0xe934bb5890d606001397b6002ae29189 0x39489e3c8dfa0889ec1900e4d07ed8703661221a21c0f92676cc78477082abcd4cec619 0x1762b31d57501352a3289af13c73594a965acbb55e7c5b52a7f9286d85a092f09fe3624a78c830857c6dfbc89679daa9374963572b21d3324283dcef4f7d797bab27c8695dd97d8d636492 0x3cc9bd526d6226e)) (by decide +kernel)
theorem nnY4 : route.{v} 1 nab3 35184370712512 ⟨⟨216,56,254,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 89 (.q 0xe8b2ff92fe9b10a017d6af005068298a 0x688b7884bbbf0976b8958c50a072a19dc450ff363989c251bf3b44038b201d28403754966ce6176692019d926d3f30b8b985d988cfb63ebbb294e5c869c3f5ce26345909c499 0x1267fd0757034b154c3ee75a0d0259f08414413799d32e5803eb08b3031a00058a 269814759454) (.d 20 (.q 0xe911e024708810a0171fd28049a0e98a 0x688b7884bbbf0976b8158c54e8e0e50365333bf8100e6c631384a37e76c80788403664806d24039e4806d5640364201ce00fec2d167488fef8d38f334900cec9369f985c5cc2ecc467db1e5dd94a72e43c9378443f75ce26345909c499 0x181272c9f507570e6d82cc535a0d0259f09014413819d32a265b6e051493031a2175ec8a 269516963870) (.d 24 (.q 0xe9f30b751e9110a015d9d70053a8718a 0x688b77335bbf0976ac9b9cc4f96387cb02437b03a1bd94ccefe05879b18c4e16b93cd68fb3d0587df207dc9a9db10806d8103e40806c4903d80806d0c4037c201ab04034f201b355900dc48068c4033f201b2a100d9c01fd85a2ce911fdf1a71e669201a79c3c608072c63fbb0277c2e6176662313c0272e0149194a72e43ce1f8477375c82e34b909c8499 0x24cffa0eae06962a987dcf141a04b3e10828826f33a65ebb17a73031a000589 269516963870) (.q 0xf9490fa638630d101208170034a9118a 0x9916d88cef5912ede7205e792ce94247f4104e64331397910dc0bef5793ac99 0xb7c33e70e1075707cc23a9e74dbc836f08de94cb9843ecbd29f7950135833314b5d1c96c632c41b158fa295627d8053ef68c9925431cd6d031b8e 269516963870)))) (by decide +kernel)
theorem nnY5 : route.{v} 1 nab3 1231453024485439 ⟨⟨216,56,254,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 8 (.q 0xd95f13e38c2d0bc01639b880862aa98a 0x3e4c317261c2484346098684116fcd1cf01930fa8977302a10fe4c4f3a9327c2473b53bfbaa66b73acdf9810987de627698c4f19bf79c0d36cbbb60d356cebcd83648691a345fb2a331a145fbf4211fc957d814bf7ea55f9834bf7ee55fea2afb32ac59c9d7268a198f70abf01998d9b30c4f3662744d727d0467a0387b04cd0eaca4f33c655fdc2afb7a55fb92afb68957f14abed7157e8cabecd891be40b0eaf143e862c3be161d4f287cd7055f972c3c7961da60b0eb9161da8b0e9f143e602c397143e67589674c4b367f2afa0161cb4b0ece84675a221a7446f24237b2ec43346219b331989ef92d6929cb604239f7965e0994f266717e0213c347171038b809c5fdda676442799bd213d4999c6a8213d3109c9a021390a4cc9018bf9918f786236d0213c6988c675c82e342999c48499 0x3024e593ea0eae21252a98a66ba130199d05e5803eb08b0e6ae002109 0x927b901eea01f4007b70071c201ef4071a501c6667c079601e3c0715f8077a01c590079996b01d6c074f01d2001c6407ee4af9d2bc84af0993bf64d6666) (.q 0xf5a57256de660db0136b41002e6ea18a 0x9916db8ac6285038ad1bed8885f0946fce0900e5080690900c2516702900f8138f334126cfd11e2e88f661a49186926f48e273fbb3c99 0x2f866626a82c4c533841ce26d308f4f1976f22d837a5975900fb2f4a7dab404d61c524f9acd998614b63020002414b2e76a9d8f455d947d80ab0808c99d4989956f6411 269596656782)) (by decide +kernel)
theorem nnY6 : route.{v} 1 nab3 39614081257130902159376777216 ⟨⟨216,56,254,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xed6bfeb89cd6051010c185803052b18a 0x9916d8cac6568df6c442f9419de6fc806c240b09459d4683f66824db7a0fe64342f97910c38e0757b39c99 0x2df0cfa2385bd5c2b308ea79db6f20dbc237a532e610fb2f4a7de5404d60c46d61f817399e8070a9109b34b8b27706da414b2429c152f4f827d80ab2808c99dd9899d6f6490 269672153422) (by decide +kernel)
theorem nnY7 : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨255,3,274,34⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 26 (.d 40 (.q 0xe200aa35b4a190a018b7c4004bfeb007 0x5d361ebb36e06305bda4ef6c89de9bd8fd 0x24c26621354746ee2f3119e63598ee34d12cad3f30714360528a57705b0d117cde3acff018b01303c615aadee0ba273aad3429ac5581d2327ea67e6124ce82191 0x3a007a401ecf01e340795a01d34071501e6) (.d 25 (.q 0x109974e008e3f9f80567e4a002b376007 0x3318aed84174c89568792ac2095082445 0x633fe740f6440e815663f6429c77b62650bcc3c87 239452123166) (.q 0xee3a5f366c6610a017812e8041af5807 0xe4d876468f5f0d1e88915d 0x4984cc426a8e8dd4e2b433c453eb31fb3602595cfffb727f027115ba29594e184fb6467e36e6461d918f0a68a0c 239452123166))) (.q 0xe0b93b28c2e186601276f60042d9e007 0xcf1933d361cc91933b361cb0464ce0d872ec64cd0d872e8b36e03459bd04ef6b49de8d1a3c5 0xe89309f3a324d5183dc4bcc73b27d663f66c04b2b9fe0bc4e58379a22b7458c01e3b5b8615bff4e4ba273aad3429ac558212390e7a685537524028f 0xd401e320079a401ed401ef007b1c07b001eac079601e6648077b01e8601dc4076b01d996201ca007934071a01fc92b84007e14af6d2bbd4ae666)) (by decide +kernel)
theorem nnY9 : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨255,35,274,41⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 26 (.d 40 (.d 39 (.q 0xdfcd9722fe9510a01708a80087719833 0xb040f5a2379890de5588de5a4379488de524379464b163258b788b370b962f78b370b162f70b372da966e142c5ec966e122c5eb966e440b17a859b838b17a459b96b4b3737111ad3e361d1e433578866d4105c5 0x6b3fe575f3fa5c19dd573a98e983cf35b3f3b74ad89598a2407 0x39c07d501f2c07b201e644078901dc807995d01d3c071801c380766) (.d 20 (.d 34 (.q 0xe7ad4ac3528890a015975d007de1d033 0x15c81e6a40f2f207b1f103d3e361d1c4b3574866b2942c5 0x6b3fe575f3fa5819dd573a98e983cf35b3f3b74ad89598a2407 0x39c07cd01d5a01e) (.q 0xee174204707990a016a703806c60b033 41920409715397 0x6b3fe575f3fa5819dd573c18e983cf35b3f3b74ad89598a2407 244820844574)) (.d 24 (.d 35 (.q 0xe8e7e6e248aec4c012936a80c326b033 0x1788de787e33a207dd166e6ef235a9052fb588d603c0396c235a091ad44f7ff4e4171245 0x9a0c988575f3fa5b4cfadec00e8005b3f3b74ad8a381687 244820844574) (.q 0xf23f9db51e7110a015a47880577b0833 2551305802077 0x1acff95d7cfe96067755cf0f3400f3e47b6c0e6dada56a5000dfb6dcd580589 244820844574)) (.q 0xec38c02582f6c5c013d7298084ed5033 0x17c81e0850f574a5e4043367456b8890ce4947f7f64175f15bdd4956e24ab6d4e4171245 0x35a1f2baf9fd216e07418ab18e983cf34242db74ad8a381688 244820844574)))) (.d 25 (.d 56 (.q 0xebd6bf411a3d1e80251e5c009ee41833 0xf0db66a6db46086e2a437571aff0910dc48b160858b9102c581962e0e2c5bf193e5546bfcd523fb7618af268fed4a1fd8a92ae221fd868fede62adca0c3fb8820bdce4176d20bcd4956e24ab6d804171121245 0x6b3fe880f6742c9f0ba1a0002c50a381687 0x39c07d301e400795a01e) (.q 0xf0a25441ca0e1df025a6e580b6f2c833 0x1ac58d347f6928fefec82ebe2417a52adcf73a321245 0x359ff2b448056e0d4f85d698301d01c2c50a385888 244820844574)) (.q 0xed4a78566c6610a016802c804ca76833 0x9640f3c361c2440f780d1eb19a3c5 0x13ed72c954aebf0768bbb9ca007b3ae5b606f38109830ada56a5000dfb6dcd7ce5ec8a 244820844574))) (.d 21 (.q 0xef9ae3b748588f801517dc006aa23033 0x5900e10906d41c4c5 0x35a1f2baf9fd200ceeab9e0c74c1e79ad9f9dba56c4c41d6500088 244820844574) (.q 0xf49150d8c2dc0660107224003382f033 83087 0xc4bf340d0aebe7f5b3bb08f71107b3d1ec806f341b049a7ed742ada56d535b39d872df134758c020b 218403))) (by decide +kernel)
theorem nnZ0 : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨275,3,293,34⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 26 (.d 40 (.q 0xe2cfc3c5b4a190a017612f8046d0e008 0x1bcd86d06c37bd9b72f9b0f619b720660b7149dea158fd 0x960b9885553d3bb8c0c86f98d6e439d344c2c50cc1c90f854a299dc1ac37636dad9a03160b62302ccecdb817c6ead5a6b555bab03c4a53d4cf104c7a00f 0x3b807a801ed401e48078601d96501ca807940071701e6) (.d 25 (.q 0xd87db4538eb6c4c014f1fe00ed11c808 0x7f4f9bba7cd054f9cdc9f3674f9be3537910665bd14cfb42e3cb971d5082445 0x12c17310aaa66b4bd783535175920c054072d9f9a501db200e18588a 0x3a007d601f3407b501eb8076648078a01dcc07995d01d40071901c3c0766) (.q 0xeef9d3366c6610a016655c003a435008 0x124d879468f644d1e8f115d 0x5a5fa9e996b5c542486c7639981967450adc8ecd8498593fc1b921ed473c45768b10010b6b76940017f499d6025726e27c54e09200490 245894586398))) (.d 21 (.q 0xf28747f748588f80153eca8030520008 16387373175133 0x2d2fd4f4cb5ae321b2ace240e6614f142b69ed826168ad90e487c2a7f4cee0d61fb1b6d6cd090615b5bb4a0021f54ceb0a9ab17f7925776e24609d28d47b1b91 245894586398) (.q 0xe17939d8c2dc0660172cdd001a668008 1722979 0xca87caaa7a77539ad8df1119a720f0ea1b3099308856c97243e153ffe01b04bcbbda52ed69b0173af81001084bb294006d923816a18c6e4b125740212 219143))) (by decide +kernel)
theorem nnZ1 : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨275,35,293,41⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 26 (.d 40 (.d 39 (.d 51 (.q 0xe3cd5b70ec970bc01482e50085ecd034 0x6b207a6103f2cb3722903f08b37327903d4f361d484b35c0866bc142c5 0x9c0e9885d6141a5c1de55f3a996a83cf3603f3bf56f4d61962407 0x3b407d801e500795d01e) (.q 0xe8404062fe8b10a0163241006789a834 0x1ac81e8e40f3f207b27903d4f361d464b37f8d1ebc142c5 0x2c281b7bf3cab976b9a20707e9208f4f84c80f301f9dfab7a6e4319600589 251263307806)) (.d 20 (.d 34 (.q 0xe385e7b1c6e0c5c013e99a00d1ca2834 0x381f8dac81e8e40f45207e7166e65a53e700143c6886739e46bfb2e3c603fbc52e3ef956d94147f7c04176f0ab61368105ef082ead105e1245 0x369ff2e458027f74ed8700022216ab051580a2441688 0x3b407d801e500796001d48071901e6) (.q 0xeeadbb24707990a015a6a2805e5b5834 0xbe40f4e361c4440f7f4d1ebb942c5 0x5036cb2572eb0c400e0ef34cc11ea8b609901e603f3bf56f4d61962408 251263307806)) (.d 24 (.d 35 (.q 0xf7c42c5248aec96020875000a02f4834 0x8c5a3f562bcf23fb4d87f6183fb5041fddb956e3a29bad105e1245 0x6d3fe8a0f6782c9f8ba1c0003050bec3c87 251263307806) (.q 0xeb40e5352aeec5c013d6c6809de90834 0xe440f6e297d864334d87f6183fb50456bde156e60ab6d6e4171245 0x369ff2eb0a0d2daa7f75600780022216ab051580a2441688 251263307806)) (.q 0xf40aa32582f6c5c013676e009c36c834 0x6cd4e643fb71082eea41745 0x36a1f2e457f3aa7f75600780022216ab051580a2441688 223239)))) (.d 25 (.d 56 (.q 0xf11a0571183d1e9024e3b20038947834 0x281b6d30db6a41b6d10db6a5858ba6327c5458ba4327c94162e80c9f13962e78c9f2b8b5fe252c5ce193e232c5cd193e484b172e64f87cb172864f95a1aff31f9b6c74b172264f86cb161a58b91721babcd7f85086eacd7f99f562bcf23fb4c87f6de905c5 0x585036f7e79572ed740f69a5d9011ea8b540fee3c5fc415be11561962408 0x3c807ac01ed801e500796001d48071901e6) (.q 0xf4c77251ca0e1e0026a3b48032111834 0x1dc55cc87f697a31c5 0x281b6592b9758621ac2379a6e60a7695e011ea8b5447db43e123aa88b42ac366f84565292762c984080d 251263307806)) (.q 0xeda480266c6610a0157a9f0044e1d834 0xbc40f4d361c4440f7f0d1ebb142c5 0x140db2c95cbac307693cb9ca207b4ae5b808f58109c30b0256dfab7a6e431984edec8a 251263307806))) (.d 21 (.q 0xf39be5f748588f8014a4b58029d40034 3519251059037 0x1dd381de7480bac307bc9a1be76b4ac23f084c32a79a2372947b63f05f6dfe6bbdadc03cabdfeb61f10c8445c605bb560a0e00b9ac6edd572a7a6e25009d44ec931b92 251263307806) (.q 0xf5862e68c2dc06600fc2dd80284d9034 436823 0x1c97fba71f910175860f793437ced695847e1944c14f30f6c6e553fc67e0bb062feb1fa34e2e583dc1ac9edd5a705a5ca08505521d44ec931b8e 223239))) (by decide +kernel)
theorem nnZ2 : route.{v} 1 nab3 35184370712512 ⟨⟨255,42,293,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 89 (.d 133 (.q 0xe3dcdc80ec9c0bc014cf05008bdf50a9 0x4747cb207da903db648debb903d9481eac9b0eb8259b5291be0496727c4438e285cf852325 0xf87fcdefaaf4b89c2b2e7542eb129e7cb5cc9e019dd22406 0x3d807db01d6301e) (.q 0xe8115d02fe8b10a0167a41006cf500a9 0x390ff9440fb5207b5c1a9d53201ac9b0eb8259b5291be049672426b3d820bcf852325 0xf87fcdefaaf4b89c2b2e7542eb129e7cb5cc9e019dd22406 260927008798)) (.d 20 (.d 34 (.q 0xe6bd5df3528890a014b6fd80842d20a9 0x1a1bc04f96e991beb88df4a46f6bd237c09a9e6e8237cf91be208decc0903d6c81e5240365520190900c68806cac9b0eb8259b5311bdc88cec312cd4c866c911acf5ca46ef905e2082ed224272125 0x7c3fe6f7d57a584e15973aa175894f3e5ae64f00e81d6ac0087 0x3d807e001e680796601d5c071c01e6) (.q 0xee72b324707990a015ea6c0061f830a9 0x50ab3d9207aec40f58361d6e4b3632353a426b338241cf852325 0xf87fcdefaaf4b09c2b2e7842eb129e7cb5cc9e019dd22406 260927008798)) (.d 24 (.d 35 (.q 0xe67a18e3dcaec45010ccf900a86148a9 0x64cc6189277808cfa6467af237cdfa9f7e34fbb784676c211d3a467662481eec40f5dca5f6a91adb253ef0c46770233b43119da2235b711ad95e29395119e23293fa937db8a46c9d11af1882e4d2842712125 0x2697efaaea6d642b29be6e42eb52dafcb5cc9e02941686 0x3d807e001e680796301e) (.q 0xf237a3551e7110a014ec0a80531500a9 0x80ac6ea40f1c205c5840b6522a3a784438c2fbcf852325 0x1f10f9bdf55e96138565cf11166253e4b3c03a6db2265e5ae7a7023199c0589 260927008798)) (.q 0xda83c3c7eef6c2601160bf80888570a9 0x1c373f910df3c86f37643794201d4843781201bb90dd9b4086f6a43763486ee04374d287cb040367621ba7100e664c81f1c40f4d201acc40f1a201b31252f77297b0a943cc086734c10dd5c86e824376a02379510dd308decfa91ac448673e10cd92c3599a11bc708cedca6230b221be14de76291aa14dc66614867485c7b1c82e24d2842712125 0xf887cdefaaf4809c2b2e7842eb129e7cb5cc9e02941686 0x3d807e201f5c07be01e6680796601d5c071c01e6)))) (by decide +kernel)
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Road19
universe v
theorem nnZ3 : route.{v} 1 nab3 1231453024485439 ⟨⟨255,42,293,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 8 (.d 9 (.d 61 (.d 69 (.q 0xf3d34d033223971019e0e9802ff4b8a9 0x394d4eec40f59361c5c40b6532a3a7a4438e285cca4d35 0xf7a913f3a526f7d879c00e94c2b9459c2b6b60b8764163ffe6f6a9fddc50ad87c706efc654114f0f808645d15c0a0d40500891392346d10dc56d40f28a13 260927008798) (.q 0xf4861051ca0d9aa01d95e5004cac88a9 0x31046845efb238fb2d97bd207f724262f3845bcf852325 0x2adf259329bdf621121385a661d1167aa0b3c1e2b2265e5ae7a7023199c0589 260927008798)) (.q 0xef96c2406a299af01cd237004efc40a9 0x90df58587ae0b0eaa100d10806ad1b0e911fdb41957d207f724262f3845bcf852325 0x55be4b26537bec4024270b4cc3a22cf5416783c5474dbcb5cf4d9dd22408 260927008798)) (.q 0xef68c1a274099bb01e3609007d8218a9 0xd24be4101ed0203ac85ef302f7b4817bd40bdea58fec747f6c8797be722a6ef905cf8a6e4ce91532125 0x55be4b26537bec4224270b4cd0badeda3a16e5ae7a6e8526ac0788 260927008798)) (.q 0xf34390066c6610a014b93d80317ad0a9 0xd43fe4903ed8207aea40f57361d6c4b3632353a784438b2fbcc44d35 0x9a5fbef7a9b5c82526f9c4a614ee932ce15b5b05c3b20b21ff37b54feee2856c3823f6659b24118b8c8ba10f0db820cd73d577e6769a085c6675d4939451f6410 260927008798)) (by decide +kernel)
theorem nnZ4 : route.{v} 1 nab3 39614081257130902159376777216 ⟨⟨255,42,293,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xe7eea1588ad6066011617b00449220a9 0x87c07ad201cc900d809beea9900ea890719100c15167351903df89672784438b2fbd5645725 0xaba913f36526f7d83f9a15c2be598961572c60e88c0de201ccc30b2265e743c39d8910335475d0020b 260927008798) (by decide +kernel)
theorem nnZ5 : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨294,3,335,41⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 1248 (.fork 137 (.d 137 (.d 147 (.q 0xe3bdd782fd02c5c015e29180ca303009 0x260a5f0c52f73d8aed64175082420825508242145 0xaa9a68efc6d665bae32c180b8004442dbd56f4e241687 251263307806) (.d 138 (.q 0xdf4164b5450045c0155b7600c5cca809 0xd3857d994bd31297d5252fa0297a4652f9f962bf5b15d0fa9dcd64175082420825508242145 0xaa9a68efc6d665bae32c180b800603f3bd56f4e241687 0x3b407db01f3807658078a01d96001d4c071901e6) (.q 0x105358d881cab7c9bad5dbc8cb0a016009 0x204908242094821125082420825508242145 0x0 0))) (.d 21 (.q 0xeed335971eff4510133eb70075012009 0x1404832e7a183bd0d70ec86f564345 0x3421f2daa9ad2002eaa39e0af2c0e79a2216deab7a6c01d6400088 251263307806) (.q 0xf4caf148c2fec3900f33c3803d261009 934975 0xd4bf5535317e544b619d6e4bad47749b039f3a7fee648430b025627b96dcdbdedcd6cd9ec8b 224263))) (.d 137 (.d 147 (.d 18 (.d 57 (.q 0xe3ade68064eb44c012b81780e0474035 0x8b207c414be673f1b214be6c08663a3fb5111fde8156eacab6d96417108645 0xde7fd181e9fdf18eb81d001c35ac7e02501686 256632029214) (.q 0xe2cf13f250e8c5c014839000b435e835 0x24c81ed840f64207b40903de081eb1103fd4b372c903fa8b37330052f9bc81ecc40f54481fbc59b92081fa659b9810a1eae94be7ac8d61c43390c7f6563fb78cb8fee55b65121fdfb905dd02ad84d96417108645 0x379ff460726224b5cfefac00f8004642dc35af4e501688 0x3c807de01e600796301d54071b01e6)) (.d 90 (.q 0x10329f72106f1c8a01d78e1007bb12035 0xb45a309327c20b876c516e9f231c5 0x281be595f18d8e1f33d73fdae3450a501685 229383) (.q 0xeb2d36b3e2f245c0147071009bb1d835 0x22881e5640f99881ec452f9491fd8e8fed77482f1041745 0x6f3fe636341a5f5cfefac00f8004642dc35af4e501687 256632029214))) (.d 138 (.d 148 (.q 0xeec585854500c5c01472c9007dfb0035 0x2f353881a9db82418e8fed77482f1041745 0x6f3fe636341a42f80e99eb9fed74642dc35af4e501687 256632029214) (.q 0xf5e439331632c95021902f005b88b835 0x642d19b9a9cd086e224039948b46584370a201c4843704201cc84993e372d1ed315e5187f6ea905c5 0xa06f9657c636387c201e4a99ebbdbff3475e0a2501687 256632029214)) (.d 145 (.d 146 (.q 0xf225a671ca0e1e202718ca00271e9835 0x28702d187f69f231c5 0x281be592c18d8e21ad237ba6e60a76b5e015ee935439921c10183521103fd31f084568292782c98c080d 256632029214) (.q 0xfbc14f93ee1548b01d7df50057fa0835 0xb46db98e07c206a76c516e9f22dc5 0x5037cb2be31b1c3e0e558cf5c2279ff9a3af050d01d6680088 256632029214)) (.q 0x102655c2392054980255621006a899035 0x168b4646e5a325187f69f231c5 0x379ff31b1a0d2f7c0d4201e4a99ebbdbff3475e1b2501688 229383)))) (.d 21 (.q 0xefd8bb371eff451012ceb58059cda035 0xbc806206a76c49069f120c5 0xde87cc6c6834803bdac67833d7089e7c35ac7e0169a22406 256632029214) (.q 0xf2fac638d8fec2b00dc26b003e37f035 348857315 0x2097ec6827afcac18c33b5d37ba8ef748113e48374166db1a652dbf6dcebeedcd8cf1ec8a 229383)))) (.fork 137 (.q 0x104070a9076efa49baa53bd049b942880a 0x10150824209421145 0x0 0) (.d 149 (.d 150 (.q 0xfc55265250f748701d2b398072b8f037 0x2ecb6c8b6c7ce792db9ff6bfcd26db56ec8e8c193e48b23f9b15e55c7f6a622dc5 0x142e32cb04d6cb0f9a6ca06d70239f620a25c1686 234503) (.q 0x105358d881cab749bad5dbc8cb0a016038 0x212084912014910245 0x0 0)) (.q 0xfb94ca87f2ef45d01430fc00431d5036 0xda841f59c9dcd 0xb2a071f16fab4699be982023a56f033e6044303dc75cc9e016daa2407 234503)))) (by decide +kernel)
theorem nnZ6 : route.{v} 1 nab3 583174644672 ⟨⟨294,42,335,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 57 (.q 0xe8083e6064eb44c01290e600ac8408ad 0x184da03b2d3e5ac6fb30e2a7a027cb61e3e5f411be78cbe77a57769881ed594be90207c194be6f0237db119dda219cf90cd94a3598a908e0b317e1148e41c7f7544176a2213b2148c6125 0xfe7fcf2feb34bf7a9eb58031001d164cfe02a48a86 270590705694) (.q 0xe4645af250e8c5c0141b9e008f2458b0 0x166c203b2f43f96234c3232e8ca1ffd086fba437996fdb40760e54f40d0fe0487fc72c5dc90de77481fb840f9e201b8840f892c5be967e66582232fdc437d621bd00c65f7486f3e0437cd21bdb26a75bd21bdb90dd9b21bcb10dd862c5bd162e832c5bc162e5f8806fc58b732c5cb562437aa21bb204377921bbb100da2886ee64377121bb33444378321bb690de7d21bb390de69521bbb90dd8486f36943d96761f3f585776a481f5a40fad237b8167d9e207b2167d44b3f330440f3b2018718ee658d857ce27cd9b8b3ebc4035c201b34967d64806ae40364dc8061463ba642c5aa900d48806cbc58b4f201c98100c10c7715900c04c7732b058b4a201ca658b46201c93100fecb3711900fd0b37324100c90a1e8f100fb8b376b90cd96213e6e652f66ca36df391bd8821bb4143eb6207af143e6a481ea850f968d4eb46968dbcb46a6968d04b469a168c9cb46b330ad72a219cc4ad70b2198892ad994e211979acd182d189108fb125f208423d429bde05377256bcb0898bf7ca46ea94dd795af5d94dd2c7f7340523381fdd08523251fd8cb2583fb111fdbea55bcc2adb78905efc82e2d2156c466a9213d1909dc4ccf0242726600cce42a4199c4846125 0x159012cb5cf6ff0fa277a9ed74b42dd364f4ea48a86 0x127ec01f8407c701e68c079a01e0807996c01d70072201c5c0766)) (by decide +kernel)
theorem nnZ7 : route.{v} 1 nab3 16734132116480 ⟨⟨294,42,335,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 90 (.q 0x1091f48010af1c85015b858808e79c8aa 0x97ef40abeb29a9c64c9f21ae1fd58af34e157de88467a42395d1fdc9e98bc288470118bed4a6f0652367e882fb64178d2adcd344272125 0x7e3fe757d57a5b500ea1f6a96d70339f6a0a2a08a87 266295730206) (.q 0xeb7de893e2f245c013f11e007ed1f8ad 0xa55601d96234d883f06b80a1fdbf48074c40391dd20b7d2103da9297d1c40f81297cd8a6db79201cea5875bc7f6763fb6528d662a5a382cd678653790291b20e3fbe920bce956c66a2213b3148c46125 0x158ff2cb58f2ff0fa1f7a9ed74a42dd164f4ea48a86 270590705694)) (by decide +kernel)
theorem nnZ8 : route.{v} 1 nab3 1213860838441008 ⟨⟨294,42,335,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 91 (.q 0xdf8d78b3e032c4c01209ae80b251d8ac 0x9654f134c381261fa8b4741a987064c3c109877d0b47b85a3bb4b47ac5a3994807ef9e587e2237e491beb18b47705a3af4b46eb91be78b0edf91befc8df66eefb2237b34d968ee48df6e46f66580d127c45a385d24faa4239e221182198d6d4b479446fb3237d6f91beec8df6846f67488cf5c46faf48deb3ca3f39f207d491be9c8decc903e5c81ed3a40f60081e74403428c773d903c1cc7732d0a7ce97207ba903c0cc7751a40f66207b0103d982207b1103d2881f42650f5794f9cd84423db233b5e467a3233b2c467686211be119d888cece811ae548d6cc1119cacc5ea4119fd4a6ec1662fd5213b2e3fb97291b794de7e29190997e59271fddf171f14ab6dd0417b620bb3455b19a9884f3e42767333cbc199c852125 0x15a2d310f2feb34bf7a9eb58031001d164cfe02a48a86 0x3fc07ea01f84071c601f04071aa01c66688079901e4c071608077d01c59c079996b01d70072101c6807f14afa92bca4ae666) (.q 0xede164b54500c5c013d9e98069f9e8af 0x1fcdc28e1e5035444828f84403601281d5100e47b502dec8403498c9f28900e9c907357100ddc806b90fecf47f6c9f1c3c30d678c92f93311b2103fbec20bcf956c66a2213b3188c46125 0x200ff9edfd6690d603a2855913bc4a79a5a16e8b27a6f21d6c40089 271664447518)) (by decide +kernel)
theorem nn0a : route.{v} 1 nab3 15 ⟨⟨294,42,335,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 140 (.d 60 (.q 0xed1c4d42c60a1780189efe8074d4b8ab 0x6c3f7261fba123f784c7efae3f39a920db994cdb547e7223f3618e3f274827021fdd1652325 0x563fcb2673cbfc422429114cd0fbdeda5216e8b17a6f2525a82108 270590705694) (.q 0xe1d99181ca0dc3a011bfa1807fa808b1 0x3b2400766e54f104c38a953fd0b46cb8ce220b0c2a7fd15df14b0eec15df1081f519a9ef881f7c46f7d2c3cccb10a9fc3cf970b9f2d0f3e5be246fd0237dc11beb708dee711bd9e32f9df8fcea081ee858799207cb903d97e2079e900c24c7732d214be9d207b9903e86207af440f5f4a5f376119f348d72e8527d5285dc64df25 0x56568bf9b683dbfc42242b114cd13c1edb420bcd08bd2115adea2408 0x127ea01e880796c01d74072001e6)) (.q 0xf02a0105c20047d018ee35808d3eb8ae 0x4f073d00a9eec40062c5c7eec5a54f061fbc83225f607e69528fcd82ca9f9a3f39d8abeb68fccf07f6ca518bc548470598bf08a4720e3fbe920bcc156e6a2213b2948c6125 0x17f5901df94f58f35c21f7bdb0539fd0116a48a86 270590705694)) (by decide +kernel)
theorem nn0b : route.{v} 1 nab3 39614081257130937618626772992 ⟨⟨294,42,335,55⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xd6bb6518b901c2701293c300642118ad 0x188dc3ef4be0ba526e70d8cbf990de5732e0a3ae0e051d182828f5ea437f6207d5100d9d0201d6900e4c8075e6f7fa321bc5100e18806d3843784201ccb0c1b9fc4806f1900db721bcb10ddf8806f44376aac86f144377421bd0a4376e21bccce90ddf886ed0437a9121bb810dd74806cb3b6a1bcf2bbb1e7d7a92bbabdc138e2bbb4e84035d48067a4039d0b3ec840399c8069a900e5c3857d694bdc1241e094bcbca5f2cc24035e201a56403960806a840349080729e4034a201a3640387a08eb6c52f27297d5852f20297cd114bc64a5f1e90cd66c521bd310dd8421bac100e7621ba6100e588806ac4375a2086e924373d21ba5e4372321bac8b411c1a08e9810ceee219e710cd0d219ccc7903dc08868b10dc2886efc13fcd481f724ff960b2b5e693fe7c9ff5a93fd1c7f733443b341fdd0243b231fdcb360433a0219a1e3fb768b8e12104b75905ee96f628423352909e3084e2b6909c846125 0x3fa1f3cbfacd21ac07450ab21f7894f34a42dd164f4ea48a88 0xd27ba01eeb01f8007c601e6840796b01d70072001e6) (by decide +kernel)
theorem nn0c : route.{v} 1 nab3 1682686273472 ⟨⟨255,56,293,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xe3500002fe9b10a015142780691f398b 0x4ed80866045b172dfcfe593f3ec97754c9d8808b62445b72d1cf6c4bb663cdcf10563812b1b46158d9cdcf280747393a3a5e747213a3c507471c3a3cc884af3e257a3a747163a3b3309b9cd895e1c7471e257b059d1d9bf09778662754ccefe2587815726c9312bc38e8e8892bfcc806c0e50300281bcc403da201b39e403a5201d72403ae201b2240387201b379100f3480765900da2201be100e7e201b2ea403622079c100d990806b64034dc807b859b8bc807a259b996b4b1c1050f0e459cd586a766201a7900d9dcb0e7240323201b3243fbe04e3cb83fba82778512ad9995cfb76cd1f664e5b0611cfe1c9f1d01794038bfb909f7884ec467171738b839c5c08e2f7642799ca213dd199c6b2213d7909e8884f3524272a321389293328070f0d201f64e9d814e1f8e6239c397d206236d4978cc930fefa8ab61373105c49ad084f2a427848499 0x12e7fd1f5f034b15cdc06755f0b259e5e16ad7e0212265186 0x1d27c101ef101f9407cb01f1407ae01e669c079d01e14078001da8079997101d80072501c7407f34ae66) (by decide +kernel)
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Road19
universe v
theorem nn0d : route.{v} 1 nab3 33501684439040 ⟨⟨255,56,293,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 20 (.d 34 (.q 0xec99a2a3528890a013fc0800631cd98b 0x75683df61e82b67286f5c2b1b2ab48dbd897665c1b055c9b2404af14257bce40bd3205b659a9d8b205a9900d6a297db84b3695353b0961d6630b9b985d9a08c4f5cd1f820fb6709cb2238be2109ec084e4cc969c3c14e1f7c62389311b2103fbe520b9355909c8499 0x12e7fd1f5f034b15cdc06785f0b259e5e16ad7e0212265186 3531005982) (.q 0xef82371540798d4013a7e28044a3718b 0xc88b766aafb8497695158cf0807b64b36be20588912e66125daa110d2c907461dcc99 0x1812f2e2011f5f0e6e834dd49a2d4259f2881645379ad32e8045f008b3a31a3181ec8a 3531005982)) (.d 24 (.d 35 (.q 0xdf4b7c657aaec2a01117b980791a798b 0x6f0c186135004f83ab0187aeee2179c6e11cd37bd634939617ee47691b30b48c68bf73731f6e0cd374e1f6d375c9f8957e055c9b266ba32453fb7e403b2cb0ed39b1e0a6275e0feda4cb0ecc6173730bb32b9f6ee383f041f6cc539728070f0c2afde077340cc2f4da57c499 0x12e7fd1f5f034b15cdc06785f0b259e5e16ad7e02fe265206 0x1127ef01e980796e01e) (.q 0xf270ea058a710ca012614e003ffea18b 0x18916e20ac77012ed0e2579e100cdc896cc240b66125daa110e54bef60915c99 0x3025e5c4023ebe0edd069ba9345a84b3e5282c8a7035a65f0b57a73a31a3181ec89 3531005982)) (.q 0xe57ac91830f6c2100f5ec1005ce7598b 0x97482d6256c11b85eec2d7e135fa134db3fd322377b373c7479e599ad65650325281b18140ca4a068e940c64a061c50399984dcefadaf484a061c50307281b05940d9854d0f95c27ba14569ba37fc48071db38ec8937325e6e7fe201c0e50300281bcc403da201b380403b8201c8900e6f2201e6900ecb201b284037e201b2ca40353201b2452f888a1e2650f4c999734a900ead54682143c4d9974719cd9a85cdf6c6fbb4837b1d37cdd12d6af06f123b1831d8c9997e4f1a1903ef03b9aa6673ab389b031d8c8499 0x610ecc4d7c088537008f9bf5094afa5060005f03de16ad7e0212265188 0x1127ef01e980796e01e))) (by decide +kernel)
theorem nn0e : route.{v} 1 nab3 1376312 ⟨⟨255,56,293,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xe095db138c2c8bc01376d4007e4d198b 0x52d80866045b172dfc81d8af659bf70239d8808b62445b7311cf6e4bb6674ac712563822b1b43958d4043795a1bce4d56c8a4af32355ccec56331355919aad98089873e4bbb0cc4eaa19dc48f9715a85f7c887321a74715257b7e403b90d4f7c40b964201b59b0edd259b61902e49366d292cdb4966cd06627f45a9b3272d907857f0e4f8e80bc9c272c8ce2e2e7170738b811c5eec84f3394427b8333d64427a9213951909c4949996322186161ef03b9a68433e520b9357109c48499 0x4b9ff47d7c0d2e5737019d57c2c967935a0bd008be011612265188 0x1127f101f98071cb01f1407ae01e669c079d01e14078001da8079997101d80072501c7407f34ae66) (by decide +kernel)
theorem nn0f : route.{v} 1 nab3 7 ⟨⟨255,56,293,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xe3b322e3b2099610180f17007836718b 0x378607b2925191928d8ad47e81928feca3ef1b97ef77c9e6397e62225189928dbc527dfbe4d9a632dca196e2ccb6d2665b6b411cae132d4c996a4932cb0f4ec964cb2d3d3a447a71a3d3b331208d2d046909e9c40f4e107a760b2fdb36b293e45a9e97208fc4abf02f0cd9301fb95132d063d3c187a7043d3a1c4cbe02f7b39a5eff0243d997bdc7243c997bdf4bdeea5ef666f62f7f297bdd02f7e0957db5cabf6855f9a62f7ce97bd982f7c8957d5950d676eeb68b2afc0157d33319ccd7921d293173617bd84bdec25ef532f7aabddd4cbdea1bddd09eefdac635994f9317d0a9787cbe6365f31c98f8d4c7f218c6a045f3975d52f32dfc2faf07f6d5a55f922afae455f1e319c9e55f6772af9c957c8cabecb3185cdcc2ecc8ad4fb69b1b3272dbbaca7ab6536397dc8dc46fdc84f54c3fc1213cdf9023f5811839c5f2a0477642799ca213dd199c6b2213d7909e8884f3524272a32138929332808270d2affe14df1198730398bf3484ee3948d547f748948e0484e978fec664987f7d455bbf2adb73105c49ad084efa667848499 0xc097965008faf88494ae6e99af85c06f0b56bf0112816fc1487 0x1127f101f9407ca01e69c079d01e14078001da8079997101d80072501c7407f34ae66) (by decide +kernel)
theorem nn0g : route.{v} 1 nab3 1231453023109120 ⟨⟨255,56,293,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xeb99e9a724660b1012b154802933898b 0x1b56077942b1afb5ad68ac6cd05636f425da299de434a06264af700807a040b6ee205aca40353201ad452f584b1b32902c3116735e902e8907ed483f666025daa110e50bef60915c99 0x2e10ef9c3b47d7c1f3692ab9d37724dbc21f1733668b4f871ed942502341e2fa35f0087311030826646278ad39a18b000d008aae05fe45b2bdcbac998286ab084909fd4995a17b2214 0x11c7ea48d6e01e) (by decide +kernel)
theorem nn0h : route.{v} 1 nab3 39614081257130902159376777216 ⟨⟨255,56,293,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xeffb8a188ad606600f4732802ee2618b 0x36ac0ef2856370559ad158d9a0ac6de64bb4533bc941b9efc80777102d88205e6120e6520585a2ce6bc205e3120e66025da9910e50bef60115c99 0x752fe103461d705d4a92aa77c4f24da6ea525336ed78b4f871e6d42502341c56dbd27a84799ae8078b2169c730afc13b622a302e5b9432bf96878370c6084909fdd995a97b2291 3698779278) (by decide +kernel)
theorem nn0i : route.{v} 1 nab3 583174644672 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 57 (.q 0xe78c7c5126eb444010723a007ed5518f 0x17f2013c9b5018625c3790eb1027cd302df39306ba3a1bdae53de6886f98b8bafd28f3824baec2b9cd699c62e66399bf6a01da921fd49469b40a61a72043fa3087f62b257b9ca1bda205b9a40f6e93e73e902daf0b0fe046b9b1d45646a17de4b5b079f6d0139654717d2213db109eb484e4b334244362237c98443464c2f54a57c499 0x18c413113367074b964f41675600d269e5e772dbe03062e5206 0x2527f801eb00797301e) (.d 139 (.q 0xe5266be3e4e943e010364d0070c61993 0x69d80b321cf08d8c9b4c6b08237b964b9626d4059a1975ca4da71c175d7adcce106d3408da6c8758813f393df969ef84373cbe7260d7a04f7a4940cd0a072d106e7a76d7a74747323a3a4e74766302eb8f9a1df4e1de8a3cd834d0f688f398d6d78a9d1e5d6718ca9fe6691500d636503641182e6444af4691a6c1a50329469b7e4039c050ded102dcf363b7652fadc81f2052f9b08807b240f7e08d76e46b66c7515f2b47f852d6c96e932d5ddecaa7e6092d656717d2213de909cab884f524272496668c886c640f9688864e443974235ec905db0084efe62318499 0x6310cc44dd9c1d2e593d079d584349a793720bd308be61161e2e5188 0x2527fa01fbc07d301e6b40797701d94072701e6) (.q 0xe539abd5c0e343500f40888067763192 0x2ce0059a59b4cf4bae6a5d7511b4059fecd7d90cae08de4a7be4cdcebdf1e0d74a281b4b5ad687373d1a7bd5737393140d984114f7535b828d0f5c8f398a6d78a140e5a6718ba9fe6709b027636503618f42e63e6cb460d96c18503be201cdb286f54816e49b1db6297c744036c1201eaaa8df3235d911ad9b05457c66fbdc837b24c4bc3387ebfa5ad752d7a44270a3b1956909c9666793c6beaa3958886464439703399699cd838ec6f46238499 0x6310cc44dd9c1d2c593d079e180349a793720bd308be61161e2e5188 0x2527fa01fb807d301e6b40797701d94072701e6))) (by decide +kernel)
theorem nn0j : route.{v} 1 nab3 16734132116480 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 90 (.q 0xffe20861c6f1c5c00e4469807282118c 0x55b404f049d073bb8fa06b4b2fdc9322da0213edfac03b843da92b93082fdc2ab93646d0de3687fb94b0ec8902eab2c3f1120e66a43de34d8e0c43d9e272c9ce2f98427b2213d5109c9664f4e1e0c827440c2f51a57c499 0x620fcc44ad8c1d2c593b039d580309a793620bd208be4116162a5188 5678501918) (.q 0xec9abaa52a7910a0132c3500468cd98f 0x6b080efe31e14ba32b1ba0ec14bb7620adab12bdaa590ada512bda5d257a8e5036902b19a140e60f22da61b9ce8ceeccd26056ce895ec9a3852e18f42974604af4a495eb593823c2895e9b240f7bc8169a640b680895efb902dbd880696640b4ccc7751902d99205b1652fa0c816c452f9af88070840362cc2eaa617669e313ec347e315639c272e5209361870f464c2f549dcc499 0x9b3fe99b383a58b27a0b3c526b934f96d0c239bfe772dbe021e2e5187 0x2527f801eb00797601d94072701e6)) (by decide +kernel)
theorem nn0l : route.{v} 1 nab3 1213860838441008 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 91 (.d 69 (.q 0xec7416b3ee25c4c0117e1c806828498d 0x28d80f383d3013e2a24ee26cb674605b11175c08baebda7bd3d9c6c9b1d1c74d97111b2d98205b9102d818d97c646b9ae545634ce3909be6f496b584b5e6909e6620886864435888d700110c499 0x1367fd3367074b164f41675600d269e5e772dbe021a2e5186 7825993758) (.q 0xe8853a60fa3343a01014f3808799098e 0x55b604f462eb831b4e422a409f04c17725d1b51b7bd81d14e065d75f5bde9ece364f8d96495ab6548174f951daed45637c438e4c4ea29c3fa4c0f01149c499 0x1025fd9c1c6b593d0499ae58035d76b36a0bd308be6117062e5208 7825993758)) (.q 0xe6fe41571b00c3300ec02a0057be5991 0x1b7782cc46cc1ce35840b39f290035ffce04ed24a06c06e75a18dcf56daf558dce4a50366372ebd89a6ecb34db26daf14281cc4ce31e469cce8bc84ec68a06d0a984ef58806c4c6e7bd201c9a7c05bf5881ee394be39201b60900f8081e81411f08e06cda8e6fe337dc19bed83d246809cb2b38be9109edc84f5a4272599ab221b5103e0e24da4288fd6389b549dcc499 0x18c433136706214f4126e6fd8262ce941c001800f3720bd308be61161e2e518a 0x2527f901eb40797601d94072701e6)) (by decide +kernel)
theorem nn0m : route.{v} 1 nab3 6 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xebdc2492d40a166016f6fd802da3698d 0x24d30198b5e00cc3ec80661f6401ffdb2b8657043d90eb100f8656843feacaec1b5e01ff854dcbda5dfec9b3f5cd9ddc577cf2f13fa26ceecabbee72efebabbe580b897fce5f784bbfb85df6611e23f9b97e02251ac5e4a3734cb78c65bb24cb78e65b70ccb77865bafccb6ce0196eeccb6b7265bb532dc5132eb332dc4132e5871fbc1932e00996b57196ea4cb6be932de4996cd6a65ba032dd4865b5771fbbb932dc4996dc4cb65c8996d64cb9ac996ac23f7631fbb1132d54c7eea83f757265a8932e597c996b64cb54c996a24cb4f0f4ecccc4cb552659b1e9e910f4eb48996cc8f4f373147d4b265a2132d00996a6e4cb2e265b19932ca8996a264cb03265b0c932f5c90f38a487a7243b38ae7a3890efc4875c8a8ea2ab9e6e1853e312ce67b549b9949edcc0f69937c99 0x204bfb20b8b6b634f5335de51b4f5372f66deaf3f6e4993eca84ad6d54a7ad171b1653c6a0fdb5745c8285b02e1029148edd40034e294d4a9039dc2013 0x2d27c701ef801eb407a301e2807997d01cf407990072601e6) (by decide +kernel)
theorem nn0n : route.{v} 1 nab3 8 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xe05e53e1ca0dc3a0103358808ce34194 0x5fc804f1dc901f8b5e013c56ec09e03c579621cd0279e975c90da719975d7dec9e066d37ea6bec855580fe79817869ef85605cb9ae61474b437b929fcd50df2d12c0ba06f7a7486f5253fb315975c68d0ef0a3cf251e6c0e687aa479ca7b48d659c62c92799ee9101da5b01d1c3a3af4fb318603a2c6cb626365bf45f3c34edb8a6c76ce6273b902d829747a6c437ac8d735f28af99a3f129cb64773794714f4953f2829cb2d38b8e1c5c58e2e0c7170338bde909e65d3213de909cab884f544271249666753c6ba46f88104fce77392230bec905db0084ef65238499 0x852fece0e35ac9e834dd74ea2e98436033720bd408be8117062e5209 0x2527fb01fc0071d401f3c071b601c666bc07a401e30078701dc0079997701d98072901c8407fb4afd12bd24ae666) (by decide +kernel)
theorem nn0o : route.{v} 1 nab3 1 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xeb7faae5c20010c014314680642ab190 0x15ee807c36c003fef2c017841fbaf03f76b032db10fde61c251bc196d24cb6ce7bb805d547eea58fdda65700b930fdd1d1fbb17132dd350dee8fcd2ae243b6a97bdc090e5e48766ac28feccd8e3528f9c272e5e87e618827464c2f54a57c499 0x183372ca0933671093164f533600d80de772dbe021e2e5186 7825993758) (by decide +kernel)
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Road19
universe v
theorem nn0p : route.{v} 1 nab3 39614081257130937618626772992 ⟨⟨294,56,335,83⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xea4425188ad606600eb2dd0042c1198f 0x3382077ef8e047e3b7823eb955ee45637c529cc6d6b669555eb66e7546b5d4a337d99bee946e765ac59befa5635acac6886e7945ad6a3b5ad98448b7c64bb5a4ac68456316257b2119dc150ff3348a808f8d42047caa56360323a424af3a2b1b27a6e70b281c6a6e704281cae85e08f6221047aa0b023e82495fcc40b9d4201e4900d60a28181940df5201b74403a2201b265e816f11bf0b78098eea84816ba100d78297c194bde3241b2f900d30806e3920eb0906cc30563e2205b1240396205b4d100d5880723e40302459d7a46b9c235b829c799a70c4e206778137db0791cd01c6654b7fd2213de109cab484e4b32b849b23201c3649be1241d790ed97c235ad91ad7e277c103fbd520ba7c4ef19af8d46fc43b118499 0x183372e2093367076f03cf549a4d7269f28a1847379b532e9845f308b4431a1c058a 0x25c7f848eb00797601d94072701e6) (by decide +kernel)
theorem nn0q : route.{v} 1 nab3 35184372088831 ⟨⟨177,84,215,111⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 10 (.q 0xe4bf26f4a8a710a01732200036ae4256 0xf030dbd186df88feb5186e6630daa461b3b30dc8061b65230d96986e6d728d99986e498c362c61b858c36ff9f6f9c8e6c0461b6e8fb6ec69ba188e6d8e47356239cd6044710dd7d1c447063c3faa2ff0517f330047311239ca4473d02cbcc9b237c08a0708a37dfa207e0900dc1207cc100de8806ee59f6c201b4100d99aa0807044036d2cfb1100d7c806cbe40366f201ab900e66dc37dbd126d4c80680403649dd595126e6486207ac900d31da692ed34e5e272b7903c9b74ecfb0fee467699a3c4e4170ba76e173870ba8f3c4e3470b95cd1d0e789ce18fee460c2ff6c47621789fc97fe1d201ec97fe63c7f705900edcbff64945ed8a2eaba3fb441fdb388417b620bcc156df0ab6cccca8070e24df68ffef47ff225eb662e403e28ffc86730876e85ffa887fea85ab9311fd810fee184866 0x1a7532e24d2bb3119b20555456a7218d419e1ae5a3fcb2186 0x150bbf06eea26e889b97006d749b2126e6) (.d 8 (.q 0xde4206e38c2d0bc0166f3a8053bb0a56 0xcd77d251b5e8c36fe47f5e08ff3a91fd5f23fa891fd938c36d9e51b4c4eae2e47f74c9775885f6e723bb5893ec7ca3747111c088ff32647794933bf8102e0233ba57033e58a5b449e6c6500ed310fc866 0x1d9a753e32aa4d2b69430e76a7218d419e1ae5a3fcb2186 0x150bbf06eeb06f7853c426e6889b97006d749b2306c689bf05ce66) (.q 0xfb8c2a76d46b8a1010cbb50020142256 0x7a11fc84f572711fd3133b90b80e7a3efee14ac866 0x698fcc864ecd3d25553a8dc45c7d05bb883c02d4fe361eb8c164199ffa25380f772fe05032ed5a2b5b2b3260b5fccb06489265c1de2b74b1d44e1de58a8a90 250011))) (by decide +kernel)
theorem nn0r : route.{v} 1 nab3 39614081257132133612399886336 ⟨⟨177,84,215,111⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xf2bf0118526509b011766300153bba56 0x1e061b7730da7986e4e30db59986d2330dff11ce0230db749237634dd0c4736ba239b50111e8917f25e8df1146fbaa403bf207c8100da60806c1ae076b24dc8c44032d70bc9bc5ff6502018f4d1e38201b865ff918667fdb11d8948071e5ffb65346e09d6e64537dc916ac866 0x374c7fd3a33276613aa5364cede9b283e10edd54b82a601fc80780ed676203d416fa4a7fb07eedf9597101a79f628262418afb9a9290a82d6bb426d32ed08eb2d2abacb0050c19f8c9648959641c4bfcab75c2958a7fc68a2b2bddddd5e5a3a019 0x150bbf06eea26e889b96d26e) (by decide +kernel)
theorem nn0s : route.{v} 1 nab3 8521213738944 ⟨⟨216,84,254,111⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 18 (.q 0xea228f42589b108015354c804788c257 0x4a5e7b923fc7930df88fed2047f6e223fab64c34c261a767574208b7c44bb61a23fc71f6e68028d98946e962238d9bbfdc8ef684779994239ae11cf7cb2f32e45635333ba2e4afff205b0b237e90806da49b66c0816ce403500c2f20100c608060a4035fe6ffcd24f173824dff1c8d8d9e2fb8723a3391d5c4f7126741347a843f83241cd490fc85aa20bc5156e1866 0x15a87d3fbb534d78059731987e1ded70dbe032a465206 0x210ff426ea89b97326e) (.d 23 (.q 0xec4807d54c9e8e3012ebae0045bf4257 0x4a5e73aee025c8130ddc9873f130da4c8fed64c39b888feae930cd498727930ca098725a8434348b60445b7191cf6a4bb6c734db04a10e38fb7340146cc48ff2c9bbc288ffec477b323bccca11cd708e7bee4f99722b1a999dd06281ff902d8591bf484036d24db34840bb220599143e6788164450f958806a806178ca55e192af7f9bff34938cce0937fcecf63678bee3b3e8d74f571a8c499d0447d4a5fda921f90afe4171866 0xad43e9fdda9a6906b65b3c398c9bcf6f6b86df01226ae5c3e07 0x210ff426ea89b97314e) (.q 0xeff9a6957e788b2012c0b2803a44a257 0x1d2f3a4916e7223fd991de5c0cee2c4af87cceed6902c8c89708b80dae0fbe94cb74488c6f6417866 0x3bb52b7c5a78dc41ad96cf0e6326f3d9b505e9045f608b226ae5c3e09 7800828526))) (by decide +kernel)
theorem nn0t : route.{v} 1 nab3 26663158349887 ⟨⟨216,84,254,111⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 8 (.d 9 (.q 0xe790c7438c2c8bc013c3340055dd9257 0x425e7e323fab04c30722dc2447f6b1223da91de5c8cee2e4af880ceeab40cc49c06d767df5965bdfae9e44c886f6417866 0xad43e9fdda9a6a1fc213b6b98cea0d20d7ec1172a465207 0x210fef26d7326e) (.q 0xe8a944d3f809947017361c8056596257 0x5091b0e47ba71d43d73bef0d5ce9dee688ef72c77b58c3bdc4917d713bdb7917d9d8ef6b877b9a1cef6b677b9b98a76a677b452ddb2a877b4b3bda58843900ef62e77b92e4218b9ded4388b7c07e77211cf6c4bb6c734db04a10e38fb7333984c4cc274010bcd8c261e61380f315ca0fbb39e329d966537f329ccc3194c8d2473a3c6f7cb2f32c06e73b46fa0c503d7201b0b237e90806da49b6680d9ef840355e056a0185e4120196900d0d815fa185d7f9bff34938cce0937fcecf63c78b933c5c6da0f9a4f7c5351d79a8e65dc5d3d3ae9c6b72f58933f8483a1241da843f371fdcd490fc85aa20bc5156e1866 0x15a7fd3fbb534d43f84276d7319d41ed70f4efc8a86 0x210ff426ea89b97626d8c9b2614e6)) (.q 0xf105af46fa6b896010fe678025e0da57 0x3a5e74e22d8891fd9788feb819dc5495f0f19ddab205c112ce10701b519f7c408c6b2413866 0x3bb52b7c5a78dc960bfea2f5b526e7bcde7caf0d994e06d4cba4115940bfe8b6ba0f7508d68dd1ec8d 7800828526)) (by decide +kernel)
theorem nn0u : route.{v} 1 nab3 39614081257132133612399886336 ⟨⟨216,84,254,111⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.q 0xebb724f86a6508c0109dfc001db0ea57 0x12979c30d76dc91fed178f5e757ac0c36b4e47fa63abce9d5e54eaf4b986d9ab4c37427579823fd3a47f66a08ff2e47fa748feb1847f8c3abc111fdf0c36cc41d5dfc8ff4191fd5c8986e875769261b1af1d96930db591fd67730daf186e69123fb511fe6e028dab24c35a261a8c8439410867e8433c421b2624c3274218b210e64f3ab9b210e3c30da3a84315421b27c47f193abc5847f50822dfd9a6ded34db828e7af733b3aa539e529b521a6e594a73639a6d8648ff5885f9abc88f644779683739d12be4f373a768df47095e065037e4817aa403b5201d5100d9b5c806c5c677ca247cd0902e588073c40ba30806e659f62201cd24036451da730240362201ce0403415da733100c45aa72a2b33d74966c64e1718201bfcc479a8cfbfec7a39c3d1af6713866 0x234ebdda9ad7d93c6e240ec42ada0afce3ebb56c026096a7f00995ce074be3794a0b9c6c0069045a165755f02db14a9b09aeb608aba1da21f1928a13 0xfd06e3b49b9c806ef453a426e6f914f789bba453ce26e6b8539626ea014e1c9b997d06cf41b98c9b2726c7c9bf69fe66) (by decide +kernel)
theorem nn0w : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨177,112,215,145⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 72 (.d 62 (.q 0xf049cb3566cf2c60130e96800e139341 0x3e13017db8700beca93f5549fcc093f6691802faf24fe6711d02fb189817d60de72e06817d94086599a4fce776ec7893f49e1964093f88d27ec7493f2149fc8b24fc1d27f06a4fd8c8de60c93f99b86c026ac1005f9803c026949bcc18d771315fff09f733ae61bc030db2051b8230dae661b9dcc36d4c61b540c363661b8a4c36d5851b1928dcca608013172bf8615fd8d758056b09f0f9096f1a1bbd9c834d95a37c351becae69b6c4816de4035ad2df23126c892df31511df9087f88c4b1866 0xffe4b4f40a245e906edd80d04e84bf06ccf70a80488de9f65e090f000b3bf10141748f019d40d6d2313fc61df0e0ae46b0645ab01513 0x142e3c01b9cf14ed41bb0053a606e6fb14f7c1bb981b6ccfb98006cfc1b9941b2706e6) (.d 118 (.q 0xf3288038825820f00fd68180156d72cb 0x14179c7489ea267b6 0x58a6ff5db8ac9e45eca761b0d9ea47488c21876da8374435a607b0a11d266ae643e0c 257179) (.d 180 (.q 0xf132990892cb21100f81ac8019a5eade 0x3a2f3bc913d4c896204636d83f5c5107e6 0x58a6ff7dd8ac9e45e782f9f2559d456d771bd41a41ae6a4fdf2188 5653340270) (.q 0xf20745f79aa423c00ff85a8017175b0b 0x421aee6c8ff11979da7227d3102e58ce72e918d04ce730891dc348c7a90bb866 0x7ef15a7a05022f46376e006a1819176f00223920e1ac98f67037a67d30d69e1eff8618708ead3bd040baac1510 8874578542)))) (.d 119 (.q 0xec51ca5120b025a013adc6803085b358 0x188440ffa444f6d225b8918efc82731b11dc748c69c48b866 0xe5b598c02075448bc87cc27707a1ed41a81af4e5ff32107 9944133742) (.d 129 (.q 0xeb20fac38624a730143ccd8027637358 0xd6300133de3015ba444f6c225b8118ef882731b11dc708c69c48b866 0x72dacc60103aa245e946ea326de546707a1ed41a81ae7a5ff32188 9944133742) (.q 0xf6bc4273ea0bb59014ea29001337db82 0x126700036f2e993a6fe5526bb3d11800d3897f2085d3513bdd7453b64fff005c010ae76cece8e677a3c89edf902ee1ae739118d8cce732111dc748c77cb2f866 0xe7b698c040d5488bd30ddbe01a0dd69be0da5f61501111cf063f61c83391c47938267d50d6a03800094df8e0af4c30a45ab81513 0x2d0bf406d7806e)))) (by decide +kernel)
theorem nn0x : route.{v} 1 nab3 39614081257132168796771975167 ⟨⟨216,112,254,145⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.d 72 (.d 62 (.d 181 (.q 0xf31575624acf2ab012ee64001535c343 0x3c12004d5cbb681916ea089ef6902fbdae723912d8dc8ee6e46375209cb441f66 0x396da630081d5322f4a376f8069422ae90468a0add4048894a066e05680f0e499f6035a887b0e11d6077a783e11 15317058158) (.q 0xefa3133604c0a620115594001880030d 0x802a009f411fda88ff42146d914bb680116d6cac747913ddf205e9b5ce3f225b1211dcb88c6d4413866 0x3fb8ad7d029917a41ba869b795180488939f65605670f0e499f5c35a807b0e11d306ae743e0d 14243312238)) (.d 118 (.q 0xf40d4c98885820e00e99be001ea17acc 0x1259a7424bb76225cfa67b6 0x2c937fbee456511b93e17cf926d6a2b83b8e6a0d50d7f41173e565209 3343) (.d 180 (.q 0xf29ffcb8965b85a00e3a73801f9942df 0xb0cd3aa25dbd912e01227db107e6 0x3e77acfd0288dca10be7e956f515c1dc73506b06bfb08b2a6ae6c3e09 12095816302) (.q 0xf26030179ea423b00ec4ab8018f11b0d 0x370e00bcbcbceff12ed64ac746913ddc205e7b5ce4d95bb11217cb08c6ce413866 0xfee2b5f40a6372906ede00d430323ede02447281c36939f4e0724cfae1ad403d8708eaf3bd0845ab0150f 14243312238)))) (.d 119 (.q 0xee94042120b025a011ba8280389e835a 0x742002d86116ed889ed2112e7091ff441399048ee7a46376209d90aab266 0x5b26f8e0c0a645e43ee13b9bd8fea0d80d60023b288a88 15317061742) (.d 129 (.q 0xed6278138624a730123d5080322b9b5a 0x3a10016c648b6dc677ad889ed1912e6c91ff441399048ee7846375209d8eaab266 0x735b4c60206aa645e43ee13b9bd8fea0d80d60023b56665208 15317061742) (.q 0x10adeca23b60bb8400ec34e801d5ec384 0x2710000ef8500076d1d003b20b001e6315003b38974cd4ba733d92000d2f48d91246d46ff007dc917ee0bc6d905e360d2e9b145e3b28a76c5d9600b4348bee0677b0c89ed3112e7491ff841399288ee7a46377209cc641f66 0xe8ed2cf5c060d6dd65e372839460d481695489f5a20c7f03d0e722f18e04658cc4c255af18af460e0b02fb8670b30e0e117c6c3315a5f764b063242a20f6f4b36885b5007bb816d22f0e1c8e683d1b 0x4d0bd506e0243ed49b97e26e)))) (by decide +kernel)
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Road19
universe v
theorem nn0H : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨13,3,97,72⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 201 (.q 0x8790a998c8f500403e72cb80273db071 12249232122145 0x57d1af78d1a29edc9d0dbe9105b56c252156858f3311607778066dd0ae421cfc1d46ae70e5d526051320a312056e4a32393575abaa90 0xad1ee2887b99356eae32e607bad55b6015b95556c855b0447fa9df8051fe277e42e4bdb77e0792f4ddf9695e3f1256c0e4bcc77eff91f15dfc377d986e3ff791ffad7bbe47b677ec9dfaf77d6666) (.fork 236 (.fork 245 (.q 0xcad63028caf5003023fd5f80152390cb 0x791ffb38ffc922 0x2a9965cab97dc617b42a73a9672b5815e01e0a8b60d6896ac0404a0928572675f44b1c2810e24154de2d31c141e1519ce2a5239598db3aa91 0x359af821eebf6bdb51794710c4c7b8cc43021ee6) (.q 0xd0652c18d4f580201e6dfa8011c9412b 0x56bb7ec26dc30bb7ce26de1936e087ff33163ff7e1ffa4ea3ff21262 0x166e32e588d70b0bdd97bed4b405fcbaf01f195fb06ec4b5b8202f0498ebfca76b1f51ab214981448646d90d83a1ca7b392e46bcb85fae9b080360fa57189c25696 0x12dbfc8ada056e595b6ee8ae9a2b95e56c6c7bf763e929af0a10f618f8087bc763e66)) (.fork 245 (.q 0xd43fdea8d0f508401e5d07001aec68cc 0x588ffde07fe433f0ffc92 0x156d52e568d6eb095a953bd4b3a5bc1af013094db04bab70f42d42db76dbc7bce7e1563065b70a37c5b2bdbaea1f98cf9a7ba8e 0x329178a10eb345dccfb95006c64438e4430610e6) (.q 0xd86a6188e4f586f01a578480138fa12c 0x9ebb7bd1ffd60ffdf87fee63ff2662a5dbc88ffc9d87fe4cac97ac48486 0xec87cf312d35b97c032e7a60ccbccab1d66833e69b4046711090cb962b9c0ca20af96f7c9b4246c6337780e2f0d0cc9ce9b921dbba8e 0xc11ee2d87b9931eed76bf2daf5f51795310c84430010e901170f06f7d5381443cd54e66)))) (by decide +kernel)
theorem nn0K : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨98,3,173,50⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 540 (.fork 157 (.q 0xc18ef4c8c8f508a0260dd980268cf829 1118590502417 0xa69a57f1aa4221f9c29881a2a58aa8d6579b84822b3de8e0fe1b6eddb8d87a59185b903a8e599e8c7eb08d9ae5f0065e3912548020f 0x3089b8706ea926dc01b94d06c641b8e01b0606e6) (.q 0xd4db18f8c8f508a01d80f380243fd072 0xba21dbc13fca0a2ecd443b0f2d58cc79c4c421861 0x18d0f8bd8d1eb6715e19e23715c4de1940cd5b3081bde2d411892b8d1550bfb301921376f544961b25005de5f97ae3129ae6b0066e0b97c0211 0x324fb8d26eb13edd41b95106c741b8f01b0906e6)) (.q 0xd066b348c8f508a01c2829803945f873 0x2a437d727fe113fdbd89fed45179d27f8e145e67d0aceca6df09b84acfac5674209908265b397d3159ece2b3cf959e80ace4c841362159e68ace52c56726b92b3c8959ca34ace4c84132104cd8043b8627f87145e7127f80945e68c21d90945d148764cd7159e1cace50656726a52b3bf959c9ecace4c84134d159dd4ace4e275b6f2b3a4c210c8430caf0ffc8485 0x4c024c73cb3f1dd8666e39c4ebc99d6a58e2b5cd79c85229b3db5db216a4440f4633b8760c5a4b5b2ade7f76fb2698b84fbdd4b6671b00352defae9eb396d14ed597489b9692b063e596949231a121496f774336926762b4f86998 0xc326e2d89b99b14e149ba3c537a7ce6c114ea89bacc539d26e60c536e7ae7714d89eb99587ac95eb057fe909ff137ffa27be279f15e79821ffd979ef1e7b3de7b379eb993aa64d6666)) (by decide +kernel)
theorem nn0L : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨98,51,173,72⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 540 (.fork 245 (.q 0xda3c0328eaf505f01916608022fb30cd 0x112b5df90ed3d28be8386e2328bd6b86e4bcdbe430516ac849b80c7e5645cf249 0x17758dfe35ed74f37189e1f37640b86aad82615f8ba16d18415f469de5674881cdb1c399ddfe3b1805087668e3087199905bfa88e 0xc145ef11762d9179923ee2f4cb6ad17adccb9f45e5ecfb95606c801b8fc1b0a10e6) (.q 0xde852d58fcf5855015e6158031e3b92d 0x13cbb7222b5ec0ffd90976f643ff841ff8d143ff267709ff6043b560a2e845170628bccfa5ab502f5a4c5ab219b73ad9d9b7e1086186 0xc6b57af1b08d04bb4bd06c7ba3ed5f25d8c8c30f2bd6fd389f938a815c7b6c71880fcf6591a4058b 0x381172ec4399910ecc32ecd17b00cb1a845e90cb8923e6608fb95b06c901b90c1b0e10e6)) (.fork 245 (.q 0xe1f0b688f8f5056015bc0d801921a8ce 0x230aae604371321bb0a95ad7928bab145d033059269b7c98c4a2e5e6df2b2adc336f18fc9 0x94eb7bf3457e8fc8d0b7315bf1cd3cee21b7cae42be81c17a0bb6aad9dd01e7fb9ab523007a55bde7afe001f5acbaed61f2c53a0188f080162bbe671be0ca0bd5cc4b3928d1a36818ac64ea14650289db1c1f4f656062ab258606ddd9253513229b 0xc93ee2f4fb99c26ec923ec4fbaf08fa226e60c9b95c06c941b9189b1006e6) (.q 0xe47c89d904f584e013edb58012e3812e 0x3de6df85c5b4b086f5651783c86f065179ff3ad813691d6c2099b40876e533f99b26d6ca43b219 0x1aa2b2002b2fba395a4ee630873fa79f0497d95d10723f01c2f2703fde5d98c90eaca02d270d3e811df3c152aecf1ee32e6ae901b0eb5d6f40624c30138af19a972832fe01a7033e586cc4bc2c51b3e8991d9938fb1922d12a1b63896f6a6cab268727ddd9495537641e 0xd13ee314fb9a13eed123ee0fbb108fac3ee6209b96106ca01b9289b1306e6))) (by decide +kernel)
theorem nn0M : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨13,73,97,95⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 236 (.fork 337 (.d 142 (.q 0xec5ee1688049abc01b931b000f1d7195 133506783682018 0x66de3f78d3029edc17f0cd21ea5a3b2eb5781798bed839025ae41c1c824ba5c9cfa312e6c953b4c246c52819d0ccb239b9f60faa90 220409921806) (.d 201 (.q 0xe537dc98c63f0c401a847200109cd195 0x7315bc514ef443ffa2 0x5e3f4b96e3dcdc2f86690f52d1d975abc0bcc5f6c1c812d720e0e4125d2e42ae7cabd34224199222d3b4d41e2819d0ccb239b9f60faa90 0x3ad5bd26bd738ae) (.q 0xf116e1e956ec82a0101e88800df07195 674435 0x5582cc83dcdbcd6e690edd9e9975b0f2acc5f23cf9b0db179c4524338f2ac3df223ac7937718ed691304c9bf5dd41f7ba8c 181403))) (.d 142 (.q 0xf40bc9e88049abc017e51a80139e11d9 0x201d2dcc99f4b0ffc8a 0xd7c589f1a7253de02ff00447d4908296ec1a18b19b1de796cc4ba82549e28e8c6598d9c1d8d906ee76f8439e8058f 223408873742) (.d 201 (.q 0xf1d773a89ea62ad01735cb0013f141d9 0x212addcc99f4b0ffc8a 0x1af8b13e34e4a7bc05fe0088fa921052dd8343163363bc30f2d1bd35a241fe8d3f62988ce8d906ee76f8439e8058e 232221106446) (.q 0xf32a0e3958ed20000e295800200ea9d9 1895043 0x18b132e5e09b5f089497c7d45ba5f08a12fdd9a379a88199880ac611bd0049e9f2240a 190619)))) (.fork 337 (.d 142 (.q 0xf4d7c9e88049abc0184e75000de7c996 8255402217162 0xbd82972e2879f84b10d62aa5808710001aca1766b09227cd8ee8cce22a2197ac2e33bf5af3c051a86c53c17f1720ddceded4e0bba8f 225749295214) (.q 0xdd0b50e90af404d016f822001124d196 0x1015ec149c69f29df8c7ff0d29dea87ff3518ffe747feec5eb98e1ff93f0ffc9484a 0x10487d0f3ef75b9ac538e7a65d7c4cab3584913e6c77466711510cc662bac0ca4ccbbef7cfb8a86c63c8089e2f2320ddce9ed4e0bba8e 0xe556f187b63007b99c1eecc32ed117afccba745e6151795910cb95b90c431c6be6)) (.d 142 (.q 0xfacc26888049abc0155749801452d9da 0x231d2eb4b2f608ffca 0x18b1b2e5ecc3670cf104c9d49a4ce2a9f2881c4137b1d6dcbfceede7581475c32efc291b80a7419f34501f63a57aa8e 235412992110) (.q 0xe16e6f791af4043013f4af801e0f89da 0x3911dbcc8763a5ccd8b073ee9034453bd3856f2153b89a9df989b7336e0fff147ff3e3ff931ff9458ffc964802f5a43538ffe0c7fe43460ffc4924a 0x18b1b2e4c365ff49bdc360a2a30e8dbba2c363678e7e6f7d4bcac6c689b183c6e0add067cd140952df02439f4058e 0xd51ee3247b9a010ed532ef117b951faf45e6311795f10c9443920431345e6)))) (by decide +kernel)
theorem nn0N : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨13,96,97,145⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 236 (.fork 425 (.d 142 (.q 0xf5a047588049abc016482d000a028239 0x1885f91c5f810b96e83ff8a 0x3873653c6a114f820bfa47d3152c20388480d546e8544d59afb07844b6c0204b049a2b9360197e8809620cae28ceafa0ebb940d01973033a164e5695 244032286990) (.q 0xe0ee88c926eda07013e2af002143aa39 0x9044713229ca4ee30f58d8cf3a5cdd8b076ca5cc67d2e731c160cbca97bc73b98a2b7bb15bca257f34145cbb31ffde24dbe426dd28ffe66c7fe5183ff2641218a 0x19b292e4c785ff71059382acd220633cbc565a07ef16a3714296a4f6f8513babc5ac627b9e28a20519d0ce989977e770c842f81492 0x1677a41eeef6bf951fcb6be691af95e10c987b92d172356c387bda63e66)) (.q 0xe9218ff8ccc6a14013d8580019ae4aa7 0x56111f8a6e71aaedca 0x20e7a5b9c8fbe80b2e42f0fc3bff7f73d6e80db420aa0e3c6e08a89 243810013454)) (.fork 425 (.q 0xe3e17e8930f0202012bfcb8011156a3c 0xc24fb3b223cae4471e229c81914fed2e710583992c88e2a45390088e48ea790b223eecdced54b9b29c57bb4267c70583922b7cc5c5cbc51ff8f65eb26a61ff9305972fc49b6c38ffc4864a 0xe2cd98f1b390a9fb8c6911f669c25aedb319f29a285137b71727203204078de7f24a8865c02fd564b929a91ebd46fe9bb76226683aa8f 0xdf1ee3487b9ac1eefd47f1517bbd1fb845e6511796410ca87b930432756c3c43dc54e66) (.q 0xebf36d08cec6a10012c16a800eac92a8 0x32088f8e8bf966cb70243f21a 0xd5a29731e77d985a90068fa23f5da84a3070de6086e1da229006033802a5183df2143a90ab188424c058f 254740394254))) (by decide +kernel)
theorem nn0O : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨98,73,173,95⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 540 (.fork 337 (.q 0xe13edc190af604d01492078014540197 0x2d180e238c7161f4ca94ef22a56bcf28b8e05176a52d5af945d3ca2ecd7c3ff7929f9f16ae192428bdcb86e0d28b80945d27a5e1630d163ff2126 0xbe87972e893a384b14d63aa5a4b2ecd781b9cc6d826765bfa2b25859afe70de5755695e59186490a2a53aebb1f19a3e332571f95a23a88f 0x2f08f8b623e632517c345d9a445e340cb6f517b24cbb045e6351796006c947b924fb1310c2d1766) (.q 0xe5fb245924f603e012f6c500077821db 0x36cb0722603bb2cbeee5a7927301e0a1cecd2cbb66990d70b4f6ccdcdd65fdc9bc0dc032b5bd44ffbb0877a63ff6ccb570c5ff6d28bcfe5ff6628bcd3c5ab7028bb3945d99be87ff6e3ff862f5ae16ae6a2d5b4d0ffc9973461a0145ce8a2e8a145c4cbfff875b83cbffea75b963228b8617ffbceb70ce9386f48eb659875b252c63ad909320c46517212126f52e796118fc926 0x11515b60f7b7de24d93f72e712cb54c052bcdcaccdbf2c47667e7adab41c2997038463e39c6c1e807fe3019e1c41c1804955262408c0c120aa9428672585ec034a446ded032be48f618a00f574af77af2b7f41b435e0d68e320b038d830eeb574103e8bc73a49a09822d49ce4a75ea6844adb6f12b2ad4962bc3ab7f9e074921d9c59d468a2b 0xde1ee349179a810edf32ef843b3d17638fb96406ca84392c1b153ee6)) (.fork 337 (.q 0xe67fcaf916f60450124a5d800ebb6998 0x14447709e33c5e9d757c93674be32521be5945e40668e024375834936ad945ce8a2ea61b7c8c0dbe4c325171436f90cd2e43f26 0x8a8ad204b7beea0649fb98d645169e009463e56491c85b1e0b9940433b614a05940cafeea7d144a01441c44b4f42305d7c2d7a3ba414d1c57587c40071a1900ed56ac09daf9d7a7cfb7d4cc83ff03943e08e14292163226bacaf728a7576ab07a8291d49717d5b641c 0x310538bd14e6338fbc73ed9a93eee032f00fbb308fb33ee640fb96606ca8439389b163ee6) (.q 0xe9080fb92af603d010c248800b4719dc 0xf9239ae91deca45ff29b5e6b0aaee2be3094806c5440364e2abb5c517322ffcf251771cb8eca6df264f28ba19b7cf0ab70cdf263f26 0x55456e0460df7573955dcc7534954f018af3b2b260e4249407ccdd0360f803828672710ee65a954b04ae7ea9f4916835107812d16ccf8b86b29ae835f6666b10e6364c2c0d8d0e8076f3564309f3bc35060a5a159329d31fc9c3e09e4e6be3232aabf4ef72937c7faa6929921dd97d131ba1 0x3308f8c623e636d179b010ee932f1cfbb4c8fb93ee658fb96a06cb8439441b193ee6))) (by decide +kernel)
theorem nn0P : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨98,96,173,145⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 540 (.fork 425 (.q 0xeaef0c0914e505b0112f82000a8dc23f 0x2f914ffcb0728114f94b0729c447ebb2fc7a447cc5e5cad2473f8553c6a57b6764039e155c24936ed8ffd87cb97463ff19238a2eb85179eca2e9851791328b87945f19c3732cc5ab3b28bc985ab4850461a 0xce9c9727aabc984cfa7e4ebf05176a65648386fcd002f329ebca6bf0450813b81b4248a0039d8a83f7be7794792514cf6992e6e926faf5745a96db53ad92cd14ae865c1d93 0xe110ef245db31eee445e50fb96906cb44393c1b1810e6) (.q 0xf19e9658d2c6a0d010a0a30010cd3aa9 0x31c88f9eedf192ab8e920e1a 0x35a9a5ca0773fa18a792cf3d473ef5c870c2e702faf2abd0d0c033862a5203df3c6470b10574a90e543e0d 257726754926)) (.fork 425 (.q 0xed432c292ee504800f4d4a8013744a42 0x41146ca0a373513edbf23bc9e4475994dce19bee84fbe8bc63f613469326df26a22d5b81b7d078d70cc8060f26 0xcfa097316b7cd84b54fe8aa599773b02bb1e2d82afb9f1a179d6d86fd3e76ab047dff4d7b19bee355e7b7ada9f1b52b9468d65dadec8f 0x5cbb406ee43ee5c9b96810d44fb6) (.q 0xf5d539b8d6c6a0600ef95500100192aa 15334103890814 0x77ebd578dab9547da5f1b887e1aefb8e67cf301194e45f1e5cab284801d6d6132700abb22b978255c4a471b63594e8d685d1ec90 250107))) (by decide +kernel)
theorem nn0Q : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨174,3,249,50⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 844 (.q 0xda7a6b98c8f508a01792a5003ee00074 0x13486e364370e21bb1690dc1486fa24ffc427fb7593fd30bfe885ff666e8906104c326f7a9825fb159e4209908269e397f4959e0b37bee959f74ace4c8413021bdc209be8acf966df2c52b3932104c841330610df3c9fe745ffac89fe4e5ff9b548772c4ff162ffcf44ff052ffccf6959efcace57456726e12b3da159cab8ace4c84136a159ea4ace54656726c72b3ce959ca5cace4c84132104d74567912b3946159c9ab4acf0c5672802b3932104d405677a2b393a159c9a4cacedc75b12190826421999121daf13ffa0eb70cba3ff2485 0x3ca7027d18fa15ae15793539ced75604de18a8715b3449662a76c830ef1bfcf18565803bd506e831180bfaba866cebe006b819d2ced358ac0aba9abae99815d331a13161877747399267c2b5046995 0x385239e48ec848ef923a748e621237f48da923995e01c9807920071701fb52b83407dc4af492b666) (.q 0xe658f458bee40bc01545ac003b8dd075 0x8321ba4900e5d21b9490de790907c44838e21fc841365920df087ef043f42096b32418412104b2104cc6a4370721bc1e437cc27fd513fd99b241804b42920c209082590826e32b38412104b62959c20908259082667308770e4ff2e2ffb3d90ed388764334a417082420961086185 0x352ff9d03f2222cb7c1ef86e779daf2c49fc3158eabe6894d056ed90821e97f9e712d30076ac0e00621802e80681f9eb3a020007362dc0e64b56ad3a2fb1d58282e33ea6967724d182195 0x3b007a701ed101e380795d01d38071601e6)) (by decide +kernel)
theorem nn0R : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨174,51,249,72⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 844 (.fork 245 (.q 0xeac1e3c8c8f508a0137a04001c8d58cf 0x5b15adc086e984376502b5a2440306201b2e5176a0dbe5046df26be241ae9b7c84087e6655b99b80876a043b219 0x2983663a45ffd6ec3b4126e2770570552c896f16bcecae9859ee9ff9cb52f434ee70a59c2d12de6d7eb0fc629d40c480481315e5b3801ea72b6eb51f54671e0f2b31f34c5f4f6a6567ab25c6873ddd35450ba015 0x3a09ba426ecd26e2c9b95b26d109b6) (.q 0xefb004f8daf587901108bc801ebcc92f 0x3fa65de900e4c936dc336f5a08065440391c86e2040393037bcb271e1337b841330a900f9c876dc1d6e04e26ccbf65b9d21db410ed219 0x8a75c9b6b0bf25c9f1f0c22deabf30685fe55e565429fe3a0d2982c26ab5744f8e91958e41056cd04c1373aa4e72a6ae51bfa264871479ede27b04d944d8d65128a10 0x3c09baa26ed326e409b95c26e)) (.q 0xea6c5398e8e4078010c69d8025878930 0x1c1beeced87424a07b2403ce201d7900e6e0201db900e688074b900d98f78df3449b6924db33640395201b164038a201b9100e55f20199900e51201a4100d262018f900c6c806b340100da0806ca403676201af900d70806cb1900d64806a80403432cf99900e4f4b3e5c4038e8b3e564039474b3e1a40386cb3e1640308201b22c59f092cffbc12e84cb3e0c59ff2825c02403658bc8064e40343cb3ffc483830b3ff24839072cff8120efc241acc83900ffcdbf7b920d44deef41b7f6cdbeceaa71c264837b9f9bddce36fe11b7d8d8dee586f76d0dbf2104cc9c4033a21ba3a403f3241f2120d838807b0483989086ff4483bb241d944836488def346df820dee841376959f30ace8413336ccdaca89373acdaee89ef3d843b5d28bd2443b232d58cd4959c4218619 0xb41598eab9603a95092cc389e018c754b2860d1af3d0ce6f67be022a2d0cb91bb882dbcac020cc47e018950d8662bde67017f8e56e9a686a9c424ced1c789cadb98c8ec95e59e5b98f199c1fa27775d4d926a62b55c6997 0xe526e35c9b9b226ee314f249bb5053bb26e674538626e9014de49b996d26cc49b9589b1d26c5853e879e66)) (by decide +kernel)
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Road19
universe v
theorem nn0S : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨250,3,335,72⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 201 (.q 0xe50d9218c8d6886013634200377dd076 0x172b1a9900ec490721900e7090736abdfcc880654403674906524483262e201f8120e2621bb0a2ce61890640e8b32665e8807cc4830826c8241841332590dea89073a4ef8f277b45920e009dee44ef6651721bb6920d889dea84ef652241841336310ecd890610c32ca43b215 0x552ffa543f22839bac1f08747f9dafacc9fc31c0f2be6797d75ae6d0c27f97f9ef22e300792c0e40621e08e80781fa5b430e0008792dc1028bb6ad3fb4375582c3338ea6a48324d302195 0x3ec07e001d6901d68071e01e6) (.q 0xee9ffda8dcd687100f60530027e78131 0x1a6a536d2b1bf337dab94a64650313281b2084aff3205a7a403ae8807444035a08173c4838b08070a48399a19b0e02503925b0ec3900ff4907a69c79a4866cac4034f3819a9c0d99f99b791900c6ce06027036df21fbc1c4e687e39bd10ec865 0x1c4eb9e05797dd3cd9838798caa2d3c61d3c3caad48a5364032b3be9f674c915870f8cdfb363c2c0c40f0b84fb7bbd008b30a6eaa129f02e5b6c0a8f96817d6ac60788893ddd7d914ba013 0x16dff248e9d2396f48e)) (by decide +kernel)
theorem nn0I : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨174,73,249,145⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 381 (.fork 844 (.fork 337 (.q 0xeaae15d92cf603c00f8f670027699999 0xe923ba01edc9f8eecb869b70c81eba403a697c67c4039a028bf5271e7728bdf271e63e24d8c126d4c28bc793be2328bc893bc828dbe4ccca667f84439c549d746439cec90ffd9c3643448ffc8499 0x11e87ceb53035b154abd6789fcd259f282123d37b6d4c7c0320a001382766ad99e8b5643a6648a30fd26591f4058e 0x3e8fbb006ee03ef588fb726e6549b96406d509b1a26e6) (.q 0xec97b61932f603800ee6a300138341dd 0x1e11fe6c89ea84776be45fbf048f83201c2112da2c8c680d18f7c51868590ceba461d6971e61e2abcb14ac866 0x32a2b7b2316fcc79e2dee5cf3a9da96a0d5cb5e2a7f5d79bfed4134e517be87e8607b897f7f0320f0009633ec86cb680aaaa08fb931ca943702d860598ca818059ef29f52dc5ddb15a8a16 0xe906e3681b9b606ee83ef64fb6689b9693ed48fb6)) (.fork 337 (.q 0xf1743e891ee485400e72f280162d299a 0xa916d99566947b76b2227bc840b612058c22ce43225fd271e691247bf230e64923b96955cc087f5898fc99 0xbf1998eb7ac0ba95214ce389e49b4c54b2e66dcaf3eade7d6780c3ececfed5095d858aebc5d5a1ac440c20991109e2be767150200535af24dbe8d295257632950a3701460a964cb7402a796827f6dc6082909bddd8d9d5ba017 0x50fb826edf26d6826e) (.q 0xed626b2936e484000e79fc800ed1b1de 0x6b23fe812eea889ec387ab42895fd040b5c08167a4034d48672a912c5c86735c118ee1fff36811dd40aaefe4133f20fb3c107d9 0x3a9d7802322fbad9fb0ee63ba04da780e57a1958d1b937828009701774ea00122d7967e2250c273d7543ddf0cfe5d061026e1ec4e4a46715f733805000eb5c2936659676e76ae5d5edca9c858aaa4909cabd49adb9936416 0x150fbe26eea26e889b97606ce01b9749b2126e6))) (.fork 844 (.fork 425 (.q 0xeff2b14934e504200e01778014f13244 0x278a36067ab96c88ed247791e703a2900d148969312ce25225eb45ae6623efde14ac866 0xe8d0a4f1b4d1c8f9bccfbc4fb816d9f36c159ddfad0bd2b284c0dd6d6932720ab964caa02aae050bcbb95b8d4a8d669b5ec8f 0xd0bbc06ee626e7c9b96a26e) (.q 0xf564ddf8e64484c00dedb580132e72ab 0x7d91fff5dbe5aedf6 0x1b15d2e66137c708fc8d57549bcf13a9f2c23c6938131670b819d00d6961ee70678188eb90f7508d6603e0e 3505844334)) (.fork 425 (.q 0xec15e9a93ce503a00db58400159d6245 0x6e44dcb0f57d2477653223ab05633c33ba044af831c0e92840b108c7ca9900d74896aac46b33259b23912c309673441f7fe483f1316b866 0x3a746a3c6d4c8a6e6f34f014ee05f6bd3b056b7bef42a72ab19001a21ad840bfd8b6b80f74e8d679c1ec8d 0x210bc306ef026e9c9b97b06cec1b9849b2426e6) (.q 0xf3c424b8f24483700d24340013fa92ac 0x7d9a6ecd8763225caaedf6 0xb14dfe7b1159406e4d85ffa1ab1a937dea773e58c7cda70282ab1d001a61ad343dff0ffbb0f7548d6643e0f 8874578542)))) (by decide +kernel)
theorem nn0J : route.{v} 1 nab3 680564733802262845669617046066764447744 ⟨⟨250,73,335,145⟩,⟨13,3,335,145⟩⟩ :=
  route.speed (.fork 381 (.q 0xf1d067e9104404700cfaea801c2fc1df 0x176f02ed80f56b3958cac95ec8912da8896d5244b60123fce123f3c827054a5c99 0x489d78c2742fbaf223670f3ba750a78d7d3a5955e94cd6c80ce0024dbe3ac31b0e3b3beb66d04b22e01348621f0f9af84116faae128db1dee46ccac0a3a21458e5af3a7bfcb375c295897dc6698a4b5dd9c5d993a016 12095816302) (.q 0xf380f729224483b00bb4a400148462ad 0x6e1f04d98334dd1529e6112e7b6c3b5912e6ef23f8ff1ec208c732494d9 0x871167a25177f6c2b6eb4db9dbf38117c344af3a66126d20f9b6197a7f6109f521fa580805690d64e2b35f1822c687bb22298a67738ce621136a2a75c45364aa62a34a00f6e491a7c5b50817b516cdcc4cdc925619b79c 0x4d0f0243d8026e)) (by decide +kernel)
end Aster71.Layers
end
end
end
