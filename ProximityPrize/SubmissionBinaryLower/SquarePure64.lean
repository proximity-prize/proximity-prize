import ProximityPrize.SubmissionBinaryLower.SquarePayer60
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.SqCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ubi ubw ucq ucz uck uf8 ucK udC ueF uby uda ueS
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def famPure {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : SqFam f where
  Fset := uns f
  S1 := uze f
  S2 := urV f
  S4 := uri f
  S14 := uy3 f
  eq_F := uAEW
  card_F := uBjK
  card_S14 := uD1k
  sdiff_S1 h₁ t := Finset.mem_sdiff.mpr ⟨h₁, t⟩
  mem_S2 h := let ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp h).2; ⟨kd, ex⟩
  mem_S14 h := (uir.mp (Finset.mem_inter.mp h).2).1
  van_S1 h := (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  van_S4 h := (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  tail1 height i hi := uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  tail2 height i hi := uxN f height i (Finset.mem_inter.mp hi).2
  tail4 height i hi := by
    have h2 := (Finset.mem_inter.mp hi).2
    obtain ⟨L, n, b, h⟩ := uACU f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L, n, b, h⟩
end ProximityPrize.SubmissionBinaryLower.ufn.SqCore

namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWLow
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 3298 6820 3299 =
 ![5443350,11968112200,0,12549457266058900,31044219911913203875,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 3298 6820 6821 =
 ![17060667,70745928442,0,74182386777962206,355468264747646995618,0,0,0]:=by
 apply udB 1048575 3298 6820 3299 1761 0 3298 0 3299 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 3298 6820 10119 =
 ![22499069,113817166981,5981336899,119345798771760384,716600844450554551676,53118109905203982098,50657439572081,9864721920901]:=by
 apply udB 1048575 3298 6820 6821 1649 1 3297 2 3297 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 3298 6820 10119 =
 ![22499069,113817166981,5981336899,119345798771760384,716600844450554551676,53118109905203982098,50657439572081,9864721920901]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 3297 6816 3298 =
 ![5440051,11957232098,0,12538048668544301,31006594357310056373,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 3297 6816 6816 =
 ![17040656,70615692160,0,74045824307358320,354566240280689189960,0,0,0]:=by
 apply udB 1048575 3297 6816 3298 1759 0 3297 0 3298 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 3297 6816 6817 =
 ![17043953,70638164512,0,74069388248423264,354726852102987848264,0,0,0]:=by
 rw[show (6817:ℕ)=6816+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 3297 6816 10113 =
 ![22479057,113659728576,5975895200,119180712840473472,715247221170590659168,53041580648188593176,50584455498496,9852753815296]:=by
 apply udB 1048575 3297 6816 6817 1648 1 3297 2 3295 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa4:
 affineMoments 1048575 3297 6816 10114 =
 ![22479058,113659738689,5975898497,119180723444709150,715247328411226070782,53041615610353623542,50584488841057,9852764685505]:=by
 rw[show (10114:ℕ)=10113+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem ufa:
 affineMoments 1048575 3297 6816 10114 =
 ![22479058,113659738689,5975898497,119180723444709150,715247328411226070782,53041615610353623542,50584488841057,9852764685505]:=
 ufa4
private abbrev cfg : SqCore.Cfg :=
 ⟨2180,3298,1144,5,5,6820,20012,21317269849,264800199,700457714,700596230,5939900000000000000,5559424,18643,241132,0,
  ⟨true,825,10658643968,128,149,427856,8477459886,19134006702,0,0⟩,⟨true,825,10658643968,128,149,427856,8477459886,34030372697,0,0⟩,
  22499069,113817166981,5981336899,119345798771760384,716600844450554551676,53118109905203982098,50657439572081,9864721920901,
  22479058,113659738689,5975898497,119180723444709150,715247328411226070782,53041615610353623542,50584488841057,9852764685505,
  5278416,93207462348,
  9547883367,27071023301784,9557442640,27103690083165,9567007390,27136383794955,9569384680,27147677507315,24313408115,85530552077536,24351898075,85706679941000,9617301535,27311610296405,9586153325,27201852062301,9617301535,27311610296405,9595734512,27234626644134,9605321180,27267428208930⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uns f).card (uri f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPure f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPure f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10609481850 3298 10604238975 3297 11236172575 (-2288) (-2278) 10 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4168728309330865758107) 15745515829898491 25914745382134462 12515405006113042 (-14250515500558370) (-876262610013856) 17081950083230 0 (-3809327566932891) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4170271696918156044603) 15745514998173345 25915221836635696 12515882168405776 (-14250032145604866) (-875784740334920) 17074338226040 0 (-3809548675177280) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4170861602919434819052) 15745293889928956 25915682229995408 12516342561765488 (-14249573764453894) (-875324346975208) 17072326017300 0 (-3809106257467628) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-8337456612710425606646) 31491031637317924 51829490727271920 25030809994358580 (-28501030980772014) (-1752525218776670) 34163900142070 0 (-7618655128427380) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-8340543387885006179638) 31491029973867632 51830443636274388 25031764318944048 (-28500064270865006) (-1751569479418798) 34148676427690 0 (-7619097344916158) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-8341723199887563728536) 31490587757378854 51831364422993812 25032685105663472 (-28499147508563062) (-1750648692699374) 34144652010210 0 (-7618212509496854) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hn : 0 ≤ n)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (nf : 0 ≤ f)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (band : t+4*n+2*m-2*v ≤ 315000)
 (sz : 0 ≤ z)
 (fc : f≤exc+m)
 (parity : 3*e ≤ 11*k+6*(n+m)+8*n-27*v)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 82000 < e ∨ t < 188000 ∨ 275000 < t ∨ k < -50000 ∨ 25000 < k) :
 t ≤ 316550 ∧
 v ≤ 18643 ∧
 t+4*n+2*m-2*v-235440 ≤ 79560 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 have feeLower:exc-z≤f:=by
  rcases cash with full|h
  · linarith only[hm,hv,res,lower,finite,joint,cross,fc,band,full]
  · exact h
 refine ⟨?_,?_,?_,?_⟩
 · linarith only[hm,apos,res,finite,joint,cross,hn]
 · linarith only[hm,apos,res,finite,joint,cross,band]
 · linarith only[band]
 · rcases hq with rfl|rfl
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,band]
     · apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,band]
     · rw [SqCore.rawMargin_of_check _rm10]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,d0,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d1,band]
       · linarith only[paid,fc,sz,feeLower,d2,hn,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d3,hn]
       · linarith only[res,joint,den,paid,fc,parity,feeLower,d4,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d5,hn]
     · rw [SqCore.rawMargin_of_check _rm11]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,d0,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d1,band]
       · linarith only[paid,fc,sz,feeLower,d2,hn,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d3,hn]
       · linarith only[res,joint,den,paid,fc,parity,feeLower,d4,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d5,hn]
     · rw [SqCore.rawMargin_of_check _rm12]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,d0,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d1,band]
       · linarith only[paid,fc,sz,feeLower,d2,hn,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d3,hn]
       · linarith only[res,joint,den,paid,fc,parity,feeLower,d4,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d5,hn]
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,band]
     · apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,band]
     · rw [SqCore.rawMargin_of_check _rm20]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,d0,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d1,band]
       · linarith only[paid,fc,sz,feeLower,d2,hn,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d3,hn]
       · linarith only[res,joint,den,paid,fc,parity,feeLower,d4,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d5,hn]
     · rw [SqCore.rawMargin_of_check _rm21]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,d0,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d1,band]
       · linarith only[paid,fc,sz,feeLower,d2,hn,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d3,hn]
       · linarith only[res,joint,den,paid,fc,parity,feeLower,d4,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d5,hn]
     · rw [SqCore.rawMargin_of_check _rm22]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,d0,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d1,band]
       · linarith only[paid,fc,sz,feeLower,d2,hn,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d3,hn]
       · linarith only[res,joint,den,paid,fc,parity,feeLower,d4,band]
       · linarith only[hm,hv,nf,res,lower,joint,den,d5,hn]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5559424)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (threeCap:(three f).card≤18643)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79561)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 79561 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWLow


namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 2662 7150 2663 =
 ![3547116,6294948528,0,6600722505273336,13179992662404533658,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2662 7150 7151 =
 ![15496416,64924190100,0,68077863585101700,335848904425713256710,0,0,0]:=by
 apply udB 1048575 2662 7150 2663 2244 0 2662 0 2663 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 2662 7150 9813 =
 ![19039538,93403215103,3145702703,97940250939761472,577340416452999739375,27975442441469112865,26679492379155,4187718052705]:=by
 apply udB 1048575 2662 7150 7151 1331 1 2661 2 2661 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 2662 7150 9813 =
 ![19039538,93403215103,3145702703,97940250939761472,577340416452999739375,27975442441469112865,26679492379155,4187718052705]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 2661 7146 2662 =
 ![3544453,6287859622,0,6593289259208839,13160205361380842644,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2661 7146 7146 =
 ![15478619,64807043724,0,67955026853538607,335014743362788464376,0,0,0]:=by
 apply udB 1048575 2661 7146 2662 2242 0 2661 0 2662 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 2661 7146 7147 =
 ![15481280,64826059230,0,67974966034203427,335157228747819268096,0,0,0]:=by
 rw[show (7147:ℕ)=7146+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 2661 7146 9807 =
 ![19021740,93268343310,3142156920,97798827782613387,576207623545246358951,27929078743289516695,26635276459820,4181423109500]:=by
 apply udB 1048575 2661 7146 7147 1330 1 2661 2 2659 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa4:
 affineMoments 1048575 2661 7146 9808 =
 ![19021741,93268353117,3142159581,97798838065985751,576207724394279132699,27929106107343377299,26635302556247,4181430190421]:=by
 rw[show (9808:ℕ)=9807+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem ufa:
 affineMoments 1048575 2661 7146 9808 =
 ![19021741,93268353117,3142159581,97798838065985751,576207724394279132699,27929106107343377299,26635302556247,4181430190421]:=
 ufa4
private abbrev cfg : SqCore.Cfg :=
 ⟨2328,2662,923,331,19,7150,17798,18879611673,235433015,787677359,787789163,5939900000000000000,5549929,19464,241132,0,
  ⟨true,734,11187917559,108,163,427842,7539278352,18725098759,0,0⟩,⟨true,734,11187917559,108,163,427842,7539278352,33681642927,0,0⟩,
  19039538,93403215103,3145702703,97940250939761472,577340416452999739375,27975442441469112865,26679492379155,4187718052705,
  19021741,93268353117,3142159581,97798838065985751,576207724394279132699,27929106107343377299,26635302556247,4181430190421,
  3907059,61139444314,
  9301556537,24409457512791,9310457312,24438402463098,9319363076,24467371465374,9322074032,24478793626654,19736552936,62952404019254,19769534058,63090915066018,12550932030,35469915287205,12515575312,35341445928216,9492277210,25034012995091,9471525350,24963536391465,9480521087,24992940436416⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uns f).card (uri f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPure f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPure f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10288617900 2662 10283375025 2661 10746299071 (-1846) (-1184) 38 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4058702831793910907565) 14982901370021938 27963387146409990 13933707820866102 (-14184981680626574) (-88112108133534) 72338130923020 0 (-2790808504092917) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4059438746719547525881) 14982900666217521 27963628439244140 13933949772726788 (-14184510988973834) (-87869497615498) 72315028727526 0 (-2790924763997414) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4059742629871606772828) 14982784406313024 27963870441562984 13934191775045632 (-14184355771885258) (-87627495296654) 72310047097994 0 (-2790692113092906) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-8117405658435159804662) 29965802721022135 55926774257318792 27867415624042544 (-28369963343244426) (-176224216155178) 144676261754194 0 (-5581617004642712) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-8118877488286433041294) 29965801313413301 55927256842987092 27867899527763916 (-28369021959938946) (-175738995119106) 144630057363206 0 (-5581849524451706) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-8119485254590551535188) 29965568793604307 55927740847624780 27868383532401604 (-28368711525761794) (-175254990481418) 144620094104142 0 (-5581384222642690) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (sz : 0 ≤ z)
 (nn : 0 ≤ exc)
 (nf : 0 ≤ f)
 (short41b : 1000*t+1278*(2*n+m) ≤ 318431000+1210*v)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (parity : 3*e ≤ 11*k+6*(n+m)+8*n-27*v)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (region : 315000 ≤ t+4*n+2*m-2*v)
 (fc : f≤exc+m)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 82000 < e ∨ t < 188000 ∨ 275000 < t ∨ k < -50000 ∨ 25000 < k) :
 t ≤ 307055 ∧
 v ≤ 19464 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_⟩
 · linarith only[hm,apos,res,joint,den,cross,region]
 · linarith only[hm,apos,res,finite,joint,cross,short41b]
 · rcases hq with rfl|rfl
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,short41b]
     · apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,short41b]
     · rw [SqCore.rawMargin_of_check _rm10]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d0]
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d1]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm11]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d0]
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d1]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm12]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d0]
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d1]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,short41b]
     · apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,short41b]
     · rw [SqCore.rawMargin_of_check _rm20]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d0]
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d1]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm21]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d0]
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d1]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm22]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d0]
       · linarith only[hv,nf,res,lower,finite,joint,parity,region,d1]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nf,res,lower,den,parity,nn,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5549929)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (threeCap:(three f).card≤19464)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 85001 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh

