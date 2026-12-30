import ProximityPrize.SubmissionBinaryLower.SquarePayer60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.SqCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ubi ubw ucq ucz uck uf8 ucK udC ueF uby uda ueS
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def FnB {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):DQK f where
  Bmv:=uns f
  S1:=uze f
  S2:=urV f
  S4:=uri f
  S14:=uy3 f
  EzO:=MsK
  Ikr:=RsB
  IeD:=Se4
  Ifa ACX t:=Finset.mem_sdiff.mpr ⟨ACX,t⟩
  FpC h:=let ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp h).2;⟨kd,ex⟩
  FnT h:=(uir.mp (Finset.mem_inter.mp h).2).1
  Ine h:=(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  Ing h:=(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  Iyk height i hi:=uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  Iyl height i hi:=uxN f height i (Finset.mem_inter.mp hi).2
  Iym height i hi:=by
    have h2:=(Finset.mem_inter.mp hi).2
    obtain ⟨L,n,b,h⟩:=FWq f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L,n,b,h⟩
end ProximityPrize.SubmissionBinaryLower.ufn.SqCore
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWLow
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem EWW:
 PU 1048575 2778 6184 2779=![3862810,7153924120,0,7501422407166940,15631088940934111225,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egd:
 PU 1048575 2778 6184 6185=![13326381,49564918408,0,51972517600171888,224521485039474212170,0,0,0]:=AGB EWW (by decide+kernel)
private theorem Ege:
 PU 1048575 2778 6184 8963=![17185023,77001793275,3575032739,80742131517630966,430822537771291860010,28389760266250709488,27074618138317,4966615680341]:=AI6 Egd (by decide+kernel)
theorem ufc:
 PU 1048575 2778 6184 8963=![17185023,77001793275,3575032739,80742131517630966,430822537771291860010,28389760266250709488,27074618138317,4966615680341]:=
 Ege
private theorem EWV:
 PU 1048575 2777 6180 2778=![3860031,7146204058,0,7493327347015321,15608600863832913643,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egb:
 PU 1048575 2777 6180 6180=![13309086,49463797726,0,51866485009787392,223889770985025596878,0,0,0]:=AGB EWV (by decide+kernel)
private theorem Egc:
 PU 1048575 2777 6180 6181=![13311863,49480959586,0,51884480503282416,224000983134824845198,0,0,0]:=AG9 Egb (by decide+kernel)
private theorem FXW:
 PU 1048575 2777 6180 8957=![17167727,76881370426,3571171320,80615859161345864,429903144596351695524,28342241354694741686,27029300519376,4959461761776]:=AI6 Egc (by decide+kernel)
private theorem K2:
 PU 1048575 2777 6180 8958=![17167728,76881379383,3571174097,80615868553429362,429903228721243587110,28342267436510615632,27029325392965,4959469473505]:=AG9 FXW (by decide+kernel)
theorem ufa:
 PU 1048575 2777 6180 8958=![17167728,76881379383,3571174097,80615868553429362,429903228721243587110,28342267436510615632,27029325392965,4959469473505]:=
 K2
private abbrev cfg:SqCore.SG:=
 ⟨1969,2778,952,403,35,6184,17296,18377934795,228896199,691383257,691499933,5939900000000000000,5559424,18396,241132,0,
  ⟨true,836,11201747666,105,144,427941,8589080704,19788731218,0,0⟩,⟨true,836,11201747666,105,144,427941,8589080704,35284005713,0,0⟩,
  17185023,77001793275,3575032739,80742131517630966,430822537771291860010,28389760266250709488,27074618138317,4966615680341,
  17167728,76881379383,3571174097,80615868553429362,429903228721243587110,28342267436510615632,27029325392965,4959469473505,
  3876544,59014199636,
  6645312800,16383737089076,6652715432,16405889140124,6660122810,16428061791185,6662062275,16435994203035,15983888969,48541177493257,16012899095,48656105986437,10045453208,27182139402747,10014450010,27075628312885,6924387800,17225435564415,6907235335,17171391052816,6914804672,17194270943249⟩
private theorem cert:SqCore.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (D1n:Bool:=true):Prop:=
 cfg.AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (uns f).card (uri f).card MW
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f (SqCore.FnB f) d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 SqCore.uzX cert hq f (SqCore.FnB f) ((uri f).card:ℤ) (by simp [cfg]) ACs height Kw d red pass
private theorem _aw:cfg.checkAW 9397329150 2778 9392086275 2777 9808064487 (-1904) (-1098) 70=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-3153431221948239429661) 11869402749879801 20025664133262126 9783034282882980 (-10524833344300530) (-453032998858716) 101863442031120 0 (-2667773040540769)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-3154338965414630392263) 11869402114673865 20025941568758916 9783312266525742 (-10524292153032124) (-452754467421186) 101822215304670 0 (-2667905173982358)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-3154674784521718860740) 11869269981232276 20026213402370532 9783584100137358 (-10524135391842232) (-452482633809570) 101812221421890 0 (-2667640764329426)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-6306862439335516052542) 23738805482591874 40051328237559522 19566068551615986 (-21049666673378094) (-906065997062142) 203726883914890 0 (-5335546077222896)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-6308677926268297977746) 23738804212180002 40051883108553102 19566624518901510 (-21048584290841282) (-905508934187082) 203644430461990 0 (-5335810344106074)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-6309349564482474914700) 23738539945296824 40052426775776334 19567168186124742 (-21048270768461498) (-904965266963850) 203624442696430 0 (-5335281524800210)=true:=by decide+kernel
theorem EVi (q:ℕ) (hq:q=1\/q=2) (t k e n m v z ZJ f ARd:ℤ)
 (hn:0<=n)
 (hm:0<=m)
 (hv:0<=v)
 (sz:0<=z)
 (nn:0<=ZJ)
 (nf:0<=f)
 (AAk:1000*t+1278*(2*n+m)<=317876000+1210*v)
 (RA:1076029767918+761999*z<=4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*ZJ)
 (Bvh:0<=e)
 (res:10*k-2*e<=8*t-2097176)
 (lower:ZJ-n<=k)
 (finite:3*e<=10*k+9*(n+m)+4*n-27*v)
 (AE6:3*e<=11*k+6*(n+m)+8*n-27*v)
 (joint:3*e+2*z<=11*k+8*(n+m)+8*n-27*v)
 (den:z<=k+2*n)
 (AFX:1000*t+1200*(n+m)<=297500000+1090*v+68*z)
 (region:t+4*n+2*m-2*v<=312000)
 (O7:241132<=f \/ZJ-z<=f)
 (degree:1048576<=3*t+4*e-5*k \/80000<e \/t<190000 \/275000<t \/k< -51000 \/25000<k):
 t<=316550/\
 v<=18396/\
 t+4*n+2*m-2*v-235680<=76320/\
 cfg.AVA q t n m v ZJ f ARd z:=by
 refine ⟨?_,?_,?_,?_⟩
 . linarith only[hn,hm,Bvh,res,finite,joint,AFX]
 . linarith only[hm,Bvh,res,finite,joint,AFX,region]
 . linarith only[region]
 . rcases hq with rfl|rfl
   . unfold SqCore.SG.AVA
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.AVy _aw
       linarith only[hm,hv,nf,res,lower,joint,den,AFX,region]
     . apply SqCore.AVz _aw
       linarith only[hm,hv,nf,res,lower,joint,den,AFX,region]
     . rw [SqCore.UH AKD]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,RA,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.UH AKE]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,RA,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.UH AKF]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,RA,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
   . unfold SqCore.SG.AVA
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.AVy _aw
       linarith only[hm,hv,nf,res,lower,joint,den,AFX,region]
     . apply SqCore.AVz _aw
       linarith only[hm,hv,nf,res,lower,joint,den,AFX,region]
     . rw [SqCore.UH AKG]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,RA,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.UH AKH]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,RA,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.UH AKI]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,RA,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,sz,nn,nf,Bvh,AAk,RA,res,lower,finite,AE6,joint,den,AFX,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5559424)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (C6N:(three f).card<=18396)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<76321)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 SqCore.DPj cert 76321 (by decide) hq f (SqCore.FnB f) ACs ALl height den red Kw C6N (by change (uns f).card<=241132;rw [JtU];exact min_le_left _ _) S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uARWLow
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem EWW:
 PU 1048575 2746 7422 2747=![3774378,6909627992,0,7245259716897404,14923423701879427889,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egd:
 PU 1048575 2746 7422 7423=![16617012,72208001734,0,75715484333688646,387597280281341932739,0,0,0]:=AGB EWW (by decide+kernel)
private theorem Ege:
 PU 1048575 2746 7422 10169=![20387270,103643785477,3452928867,108678254369918768,664091518754985462821,31844559264743564598,30369374032015,4741735981141]:=AI6 Egd (by decide+kernel)
theorem ufc:
 PU 1048575 2746 7422 10169=![20387270,103643785477,3452928867,108678254369918768,664091518754985462821,31844559264743564598,30369374032015,4741735981141]:=
 Ege
private theorem EWV:
 PU 1048575 2745 7418 2746=![3771631,6902084730,0,7237350044717385,14901703742073095715,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egb:
 PU 1048575 2745 7418 7418=![16598607,72082364442,0,75583744241909385,386669079016868806755,0,0,0]:=AGB EWV (by decide+kernel)
private theorem Egc:
 PU 1048575 2745 7418 7419=![16601352,72102726852,0,75605095752208995,386827464520271313735,0,0,0]:=AG9 Egb (by decide+kernel)
private theorem FXW:
 PU 1048575 2745 7418 10163=![20368864,103499286732,3449155864,108526736633833035,662833680318327404565,31793483738168962110,30320664557792,4734826358640]:=AI6 Egc (by decide+kernel)
private theorem K2:
 PU 1048575 2745 7418 10164=![20368865,103499296895,3449158609,108526747290498015,662833788622013596305,31793512990714332210,30320692455227,4734833893665]:=AG9 FXW (by decide+kernel)
theorem ufa:
 PU 1048575 2745 7418 10164=![20368865,103499296895,3449158609,108526747290498015,662833788622013596305,31793512990714332210,30320692455227,4734833893665]:=
 K2
private abbrev cfg:SqCore.SG:=
 ⟨2417,2746,956,385,35,7422,18406,19533397633,244780763,646605331,646720663,5939900000000000000,5550913,19378,241132,0,
  ⟨true,894,10777047182,116,137,427948,9183723117,19958673147,0,0⟩,⟨true,894,10777047182,116,137,427948,9183723117,35326570569,0,0⟩,
  20387270,103643785477,3452928867,108678254369918768,664091518754985462821,31844559264743564598,30369374032015,4741735981141,
  20368865,103499296895,3449158609,108526747290498015,662833788622013596305,31793512990714332210,30320692455227,4734833893665,
  4185368,67730585230,
  10358430880,28138031299140,10367982536,28170204174540,10377539354,28202402841873,10380461507,28215133688443,21950493591,72490941348925,21985879745,72644858348017,14453959782,42658281818238,14415196965,42510955041225,10718295192,29358876627663,10695816775,29279511685200,10705549696,29312594878785⟩
private theorem cert:SqCore.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (D1n:Bool:=true):Prop:=
 cfg.AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (uns f).card (uri f).card MW
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f (SqCore.FnB f) d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 SqCore.uzX cert hq f (SqCore.FnB f) ((uri f).card:ℤ) (by simp [cfg]) ACs height Kw d red pass
private theorem _aw:cfg.checkAW 10661910600 2746 10656667725 2745 11147929063 (-1912) (-1142) 70=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-3564852821375897315891) 13170513114646960 24640974770763026 12282060312158720 (-12544764365366784) (-70178644633504) 110743340075690 0 (-2437837490031913)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-3565660721614062536003) 13170512360998955 24641240677910076 12282326926510302 (-12544216935919098) (-69911323459378) 110696886488370 0 (-2437965108900446)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-3565996230038371357900) 13170384742130422 24641507401042028 12282593649642254 (-12544057627437566) (-69644600327426) 110687121520150 0 (-2437709731663834)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-7129705637238728972406) 26341026208925055 49281949503417674 24564120605322698 (-25089528711332468) (-140357289158438) 221486679980090 0 (-4875674976293568)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-7131321437715059412630) 26341024701629045 49282481317711774 24564653834025862 (-25088433852437096) (-139822646810186) 221393772805450 0 (-4875930214030634)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-7131992454563677056424) 26340769463891979 49283014763975678 24565187280289766 (-25088115235474032) (-139289200546282) 221374242869010 0 (-4875419459557410)=true:=by decide+kernel
theorem EVi (q:ℕ) (hq:q=1\/q=2) (t k e n m v z ZJ f ARd:ℤ)
 (hn:0<=n)
 (hm:0<=m)
 (hv:0<=v)
 (sz:0<=z)
 (nn:0<=ZJ)
 (nf:0<=f)
 (AAk:1000*t+1278*(2*n+m)<=317876000+1210*v)
 (RA:1076029767918+761999*z<=4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*ZJ)
 (Bvh:0<=e)
 (res:10*k-2*e<=8*t-2097176)
 (lower:ZJ-n<=k)
 (finite:3*e<=10*k+9*(n+m)+4*n-27*v)
 (AE6:3*e<=11*k+6*(n+m)+8*n-27*v)
 (joint:3*e+2*z<=11*k+8*(n+m)+8*n-27*v)
 (den:z<=k+2*n)
 (AFX:1000*t+1200*(n+m)<=297500000+1090*v+68*z)
 (region:312000<=t+4*n+2*m-2*v)
 (O7:241132<=f \/ZJ-z<=f)
 (degree:1048576<=3*t+4*e-5*k \/80000<e \/t<190000 \/275000<t \/k< -51000 \/25000<k):
 t<=308039/\
 v<=19378/\
 cfg.AVA q t n m v ZJ f ARd z:=by
 refine ⟨?_,?_,?_⟩
 . linarith only[hm,Bvh,res,joint,den,AFX,region]
 . linarith only[hm,Bvh,AAk,res,finite,joint,AFX]
 . rcases hq with rfl|rfl
   . unfold SqCore.SG.AVA
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.AVy _aw
       linarith only[hm,hv,nf,AAk,res,lower,joint,den,AFX]
     . apply SqCore.AVz _aw
       linarith only[hm,hv,nf,AAk,res,lower,joint,den,AFX]
     . rw [SqCore.UH AKD]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,nn,RA,res,lower,AE6,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.UH AKE]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,nn,RA,res,lower,AE6,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.UH AKF]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,nn,RA,res,lower,AE6,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
   . unfold SqCore.SG.AVA
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.AVy _aw
       linarith only[hm,hv,nf,AAk,res,lower,joint,den,AFX]
     . apply SqCore.AVz _aw
       linarith only[hm,hv,nf,AAk,res,lower,joint,den,AFX]
     . rw [SqCore.UH AKG]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,nn,RA,res,lower,AE6,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.UH AKH]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,nn,RA,res,lower,AE6,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.UH AKI]
       rcases O7 with full|feeLower
       . linarith only[hm,hv,nn,RA,res,lower,AE6,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,AE6,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,AE6,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5550913)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (C6N:(three f).card<=19378)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 SqCore.DPj cert 82995 (by decide) hq f (SqCore.FnB f) ACs ALl height den red Kw C6N (by change (uns f).card<=241132;rw [JtU];exact min_le_left _ _) S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh
