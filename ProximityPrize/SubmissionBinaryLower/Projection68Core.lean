import ProximityPrize.SubmissionBinaryLower.P6Site74
import ProximityPrize.SubmissionBinaryLower.P6Global74
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.CompanionHaX68
import ProximityPrize.SubmissionBinaryLower.CompanionCharge69
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionEa64
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthFlat70
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Projection68Core
open Int.Internal.Linear
open Lean (RArray)
/- Each block stores up to 64 variable-width entries. The checker reads offsets
   in 16-bit lanes. Spread the shorter fields into those lanes, then form all
   prefix sums with one multiplication. Clause literals and resolution indices
   are widened in the same way. All resulting entries still go through chunk. -/
private def fill77 (n:Nat):=Nat.sub (Nat.shiftLeft 1 n) 1
private def spread77 (w k full:Nat):Nat->Nat->Nat
 | 0,x => x
 | i+1,x =>
  let step:=Nat.shiftLeft 1 i
  let mask:=Nat.mul (Nat.div full (fill77 (Nat.mul (Nat.mul 2 w) step))) (fill77 (Nat.mul k step))
  let lo:=Nat.land x mask
  spread77 w k full i (Nat.lor lo (Nat.shiftLeft (Nat.xor x lo) (Nat.mul (Nat.sub w k) step)))
private def prefix77 (k x:Nat):=
 Nat.shiftLeft (Nat.mul (spread77 16 k (fill77 1024) 6 x) (Nat.div (fill77 1024) 65535)) 16
def idx77 (x:Nat):=prefix77 10 x
def packed77 (w k n lengths values:Nat):Nat × Nat:=
 let gap:=if w=16 then 4 else 2
 (Nat.add (Nat.mul w (prefix77 8 lengths)) (Nat.mul gap (Nat.div (fill77 1040) 65535)),
  spread77 w k (fill77 (Nat.shiftLeft w n)) n values)
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000
noncomputable abbrev l {α:Type}:=@RArray.leaf α
noncomputable abbrev b {α:Type}:=@RArray.branch α
private noncomputable abbrev a:=Expr.add
private noncomputable abbrev k:=Expr.num
private abbrev m:=Expr.mulL
noncomputable abbrev v:=Expr.var
abbrev M0 (coeff:Int) (j:Nat):=m coeff (v j)
abbrev M (coeff:Int) (j:Nat) (tail:Expr):=a (M0 coeff j) tail
abbrev V (j:Nat) (tail:Expr):=a (v j) tail
abbrev C (coeff:Int) (tail:Expr):=a (k coeff) tail
abbrev G (j:Nat):=M0 (-1) j
abbrev N (j:Nat) (tail:Expr):=a (G j) tail
abbrev T (j:Nat) (tail:Expr):=M 2 j tail
abbrev M₂ (j:Nat) (tail:Expr):=M (-2) j tail
namespace Trace
/- The global wall uses the shared Trace75 checker. The following certificates
   prove the additional pointwise grades consumed only by this projection. -/
theorem row0 {za ze zi zm:ℤ} (given:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0))):0<=(-1)*zm\/0<=ze+((-1)*zi+(za+((-1)*zm)))\/0<=(-1)*ze+(zi+((-1)*za+(zm+(2*(((((za+ze)-zi)-zm)/2))))))\/False:=by omega
theorem row1 (zT zf zpi zzd:ℤ):0<=(-4)*zzd+(zpi+((-1)*((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/0<=(-1)*zf+((-4)*zT+((-1)*((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/False:=by omega
theorem row2 {zl zo zs:ℤ} (given:((zs>0)->(zl=(2*zs-zo)))):0<=(-1)*zs\/0<=zo+(zl+((-2)*zs))\/False:=by omega
theorem row3 {ze zf zg1 zzd:ℤ} (given:(((4*(zg1-zzd))>=ze)\/((4*(zg1-zzd))>=(zf-(4*zzd))))):0<=(-1)*ze+((-4)*zzd+4*zg1)\/0<=(-1)*zf+(4*zg1)\/False:=by omega
theorem row4 {zg1 zzd:ℤ} (given:((zg1=0)\/(zzd=0))):0<=(-1)*zg1\/0<=(-1)*zzd\/False:=by omega
theorem row5 (zm ztheta:ℤ):0<=(-1)*((max 0 (2*zm-ztheta)))\/0<=2*zm+((-1)*ztheta+((-1)*((max 0 (2*zm-ztheta)))))\/False:=by omega
theorem row6 (za ze zh zi zm:ℤ):0<=(-1)*ze+(4*zi+(4*zm+((-1)*((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/0<=2*zi+(za+(2*zm+((-1)*zh+((-1)*((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))))\/False:=by omega
theorem row7 (za ze zh zi zm:ℤ):0<=3*zi+(za+((-1)*((max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/0<=((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))+((-1)*((max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem row8 (za ze zi zm ztheta:ℤ):0<=(-1)*((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi)))\/0<=(-1)*ze+(zi+((-1)*za+(ztheta+((-1)*(((zm+1)/2))+((-1)*((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))))))))\/False:=by omega
theorem row9 {zR za zi zm ztheta:ℤ} (given:(((ztheta-zm)<((zm+1)/2))->((((ztheta-zm)-zi)-za)=2*zR))):0<=(-1)*zm+(ztheta+((-1)*(((zm+1)/2))))\/0<=(-1)*zi+((-1)*za+((-1)*zm+(ztheta+((-2)*zR))))\/False:=by omega
theorem row10 (zm ztheta:ℤ):0<=(-1)*(((zm+1)/2))+(((min ((zm+1)/2) (ztheta-zm))))\/0<=zm+((-1)*ztheta+(((min ((zm+1)/2) (ztheta-zm)))))\/False:=by omega
theorem row11 {zU zY zZ:ℤ} (given:((zZ>=zU)\/(zZ>=zY))):0<=(-1)*zU+(zZ)\/0<=(-1)*zY+(zZ)\/False:=by omega
theorem row12 {ze zg zy zyy:ℤ} (given:(((zy-(4*zyy))>=ze)\/((zy-(4*zyy))>=(4*(zg-zyy))))):0<=(-1)*ze+(zy+((-4)*zyy))\/0<=zy+((-4)*zg)\/False:=by omega
theorem row13 {zU zY zZ:ℤ} (given:((zY>=zU)\/(zY>=zZ))):0<=zY+((-1)*zU)\/0<=zY+((-1)*zZ)\/False:=by omega
theorem row14 {ze zg zy zyy:ℤ} (given:((ze>=(zy-(4*zyy)))\/(ze>=(4*(zg-zyy))))):0<=ze+((-1)*zy+4*zyy)\/0<=ze+((-4)*zg+4*zyy)\/False:=by omega
theorem row15 {zY zx:ℤ} (given:((zY>=zx)\/(zY>=0))):0<=(-1)*zx+(zY)\/0<=zY\/False:=by omega
theorem row16 (za ze zi zm zo zyy:ℤ):0<=(-1)*((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))+(((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))\/0<=(-1)*ze+((-1)*zo+((-2)*zyy+(((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))))\/False:=by omega
theorem row17 (za ze zi zm:ℤ):0<=(-1)*((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))\/0<=(-1)+(za+(((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))+((-1)*((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))))))\/False:=by omega
theorem row18 (za ze zi zm:ℤ):0<=(-1)*((((za+(3*(ze-zi)))+1)/2))+(((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))\/0<=(-2)*ze+(zi+((-1)*(((zm+1)/2))+(((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))))\/False:=by omega
theorem row19 {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)*zy+(((if (zg>0) then 1 else 0)))\/False:=by omega
theorem row20 {zR zT zf zg1 zpi zs zzd:ℤ} (given:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\(4*zs<=(max (zpi-(4*zzd)) ((-zf)-(4*zT))))))):0<=(-1)*zs\/0<=(-1)*zs+(((max ((-zzd)-zR) ((-zg1)-zT))))\/False:=by omega
theorem row21 {zU zY zZ:ℤ} (given:((zU>=zZ)\/(zU>=zY))):0<=zU+((-1)*zZ)\/0<=(-1)*zY+(zU)\/False:=by omega
theorem row22 (zR zT zg1 zzd:ℤ):0<=(-1)*zzd+((-1)*zR+((-1)*((max ((-zzd)-zR) ((-zg1)-zT)))))\/0<=(-1)*zg1+((-1)*zT+((-1)*((max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
theorem row23 {zY zx:ℤ} (given:((zx<=0)\/(zY<=0))):0<=(-1)*zx\/0<=(-1)*zY\/False:=by omega
theorem row24 {zY zx:ℤ} (given:((zx>=zY)\/(zx>=0))):0<=zx+((-1)*zY)\/0<=zx\/False:=by omega
theorem row25 (za ze zi zm:ℤ):0<=ze+((-1)*zi+(za+((-1)*zm+((-2)*(((((za+ze)-zi)-zm)/2))))))\/False:=by omega
theorem row26 (za ze zi zm zo zyy:ℤ):0<=ze+(zo+(2*zyy+((-1)*((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))))\/False:=by omega
theorem row27 (za ze zi zm:ℤ):0<=2*ze+((-1)*zi+((((zm+1)/2))+((-1)*((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))))\/False:=by omega
theorem row28 (zT zf zpi zzd:ℤ):0<=4*zzd+((-1)*zpi+(((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/False:=by omega
theorem row29 (zT zf zpi zzd:ℤ):0<=zf+(4*zT+(((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/False:=by omega
theorem row30 {za ze zh zi zm zpi:ℤ} (given:(zpi=(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))):0<=zpi+((-1)*((max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem row31 (za ze zi zm ztheta:ℤ):0<=((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi)))\/False:=by omega
theorem row32 (za ze zi zm ztheta:ℤ):0<=ze+((-1)*zi+(za+((-1)*ztheta+((((zm+1)/2))+(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))))))))\/False:=by omega
theorem row33 {zi zl zm ztheta:ℤ} (given:(zl<=((max 0 (2*zm-ztheta))+2*zi))):0<=2*zi+((-1)*zl+(((max 0 (2*zm-ztheta)))))\/False:=by omega
theorem row34 {zf zl:ℤ} (given:((zl%2)=zf)):0<=zl+((-1)*zf+((-2)*(zl/2)))\/False:=by omega
theorem row35 {zf zl:ℤ} (given:((zl%2)=zf)):0<=(-1)*zl+(zf+(2*(zl/2)))\/False:=by omega
theorem row36 (zm ztheta:ℤ):0<=(-2)*zm+(ztheta+(((max 0 (2*zm-ztheta)))))\/False:=by omega
theorem row37 {za zz:ℤ} (given:(zz=(za%2))):0<=zz+((-1)*za+(2*(za/2)))\/False:=by omega
theorem row38 (zm:ℤ):0<=1+(zm+((-2)*(((zm+1)/2))))\/False:=by omega
theorem row39 (zm ztheta:ℤ):0<=(((zm+1)/2))+((-1)*((min ((zm+1)/2) (ztheta-zm))))\/False:=by omega
theorem zbJ {zm ztheta:ℤ} (given:(zm<=2*ztheta)):0<=(-1)*zm+(2*ztheta)\/False:=by omega
theorem zdZ (za ze zh zi zm:ℤ):0<=ze+((-4)*zi+((-4)*zm+(((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/False:=by omega
theorem zAN (za ze zh zi zm:ℤ):0<=(-3)*zi+((-1)*za+(((max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/False:=by omega
theorem zjz (za ze zh zi zm:ℤ):0<=(-1)*((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))+(((max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem zg6 (za ze zh zi zm:ℤ):0<=(-2)*zi+((-1)*za+((-2)*zm+(zh+(((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))))\/False:=by omega
theorem zaf {zg zo ztheta:ℤ} (given:(ztheta=(zo+2*zg))):0<=(-1)*zo+(ztheta+((-2)*zg))\/False:=by omega
theorem ztX (zm ztheta:ℤ):0<=((max 0 (2*zm-ztheta)))\/False:=by omega
theorem zdz {za zh zo zy:ℤ} (given:((za+zh)=(2*zo+zy))):0<=za+(zh+((-2)*zo+((-1)*zy)))\/False:=by omega
theorem zd5 {zT zpi:ℤ} (given:(4*zT>=((-zpi)-1))):0<=1+(zpi+4*zT)\/False:=by omega
theorem wzU {za ze zh zi zm zpi:ℤ} (given:(zpi=(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))):0<=(-1)*zpi+(((max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem wz0 {zR ze zpi:ℤ} (given:(4*zR>=(((-zpi)-1)+ze))):0<=1+((-1)*ze+(4*zR+(zpi)))\/False:=by omega
theorem zaO {ze zi:ℤ} (given:(zi<=ze)):0<=ze+((-1)*zi)\/False:=by omega
theorem zBW {zQ zd zg1:ℤ} (given:(zQ=(zd+2*zg1))):0<=(-1)*zd+(zQ+((-2)*zg1))\/False:=by omega
theorem zqQ (zm ztheta:ℤ):0<=(-1)*zm+(ztheta+((-1)*((min ((zm+1)/2) (ztheta-zm)))))\/False:=by omega
theorem zab {zg zo ztheta:ℤ} (given:(ztheta=(zo+2*zg))):0<=zo+((-1)*ztheta+2*zg)\/False:=by omega
theorem zd9 {zR za zi zm ztheta:ℤ} (given:(((min ((zm+1)/2) (ztheta-zm))-zi)<=(za+2*zR))):0<=zi+(za+(2*zR+((-1)*((min ((zm+1)/2) (ztheta-zm))))))\/False:=by omega
theorem zcr {zQ zd zg1:ℤ} (given:(zQ=(zd+2*zg1))):0<=zd+((-1)*zQ+2*zg1)\/False:=by omega
theorem zcT {zQ zR za ze zg zi zm zo ztheta:ℤ} (given:(((((zo+zg)-za)-zR)-(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)):0<=za+((-1)*zo+((-1)*zg+(zQ+(zR+(((((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)))))))\/False:=by omega
theorem zbx (za ze zi zm ztheta:ℤ):0<=1+(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi)))+((-2)*((((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2))))\/False:=by omega
theorem zdL {zR zT zU za zg zo:ℤ} (given:(zU=((((zo+2*zg)+zT)-za)-(2*zR)))):0<=za+((-1)*zo+((-2)*zg+(2*zR+((-1)*zT+(zU)))))\/False:=by omega
theorem qao (zR zT zg1 zzd:ℤ):0<=zzd+(zR+(((max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
theorem zaM {zd zf zo:ℤ} (given:(zo=(2*zd+zf))):0<=(-1)*zo+(zf+2*zd)\/False:=by omega
theorem qZo {zf zy:ℤ} (given:(zy=zf)):0<=zy+((-1)*zf)\/False:=by omega
theorem zbj (za ze zi zm:ℤ):0<=((((za+(3*(ze-zi)))+1)/2))+((-1)*((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))\/False:=by omega
theorem zbK (za ze zi:ℤ):0<=(-3)*ze+(3*zi+((-1)*za+(2*((((za+(3*(ze-zi)))+1)/2)))))\/False:=by omega
theorem zbX (za ze zi zm:ℤ):0<=1+((-1)*za+((-1)*((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))+(((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))))))\/False:=by omega
theorem zsY (za ze zi zm zo zyy:ℤ):0<=((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))+((-1)*((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))\/False:=by omega
theorem zcX (za ze zi:ℤ):0<=1+(3*ze+((-3)*zi+(za+((-2)*((((za+(3*(ze-zi)))+1)/2))))))\/False:=by omega
theorem wvL {ze:ℤ} (given:(ze<=1)):0<=1+((-1)*ze)\/False:=by omega
theorem zdJ {zT zi zk:ℤ} (given:(((zT+zk)+3*zi)>=0)):0<=3*zi+(zk+(zT))\/False:=by omega
theorem zaF {ze:ℤ} (given:(ze>=0)):0<=ze\/False:=by omega
theorem zau {zR zY za zg zl zo:ℤ} (given:(2*zY=((((zo+2*zg)-zl)-(2*za))-(4*zR)))):0<=2*za+((-1)*zo+((-2)*zg+(zl+(4*zR+2*zY))))\/False:=by omega
theorem row72 {zR zZ za zg zo zyy:ℤ} (given:(zZ=((((zo+zg)+zyy)-za)-zR))):0<=(-1)*za+(zo+(zg+((-1)*zR+(zyy+((-1)*zZ)))))\/False:=by omega
theorem xxb {zyy zzd:ℤ} (given:(zyy=zzd)):0<=zzd+((-1)*zyy)\/False:=by omega
theorem zbA {zg1:ℤ} (given:(zg1>=0)):0<=zg1\/False:=by omega
theorem zdW {zR zT zU za zg zo:ℤ} (given:(zU=((((zo+2*zg)+zT)-za)-(2*zR)))):0<=(-1)*za+(zo+(2*zg+((-2)*zR+(zT+((-1)*zU)))))\/False:=by omega
theorem wuS {zg zg1:ℤ} (given:(zg=zg1)):0<=(-1)*zg+(zg1)\/False:=by omega
theorem wyP {zh zi:ℤ} (given:(zh>=(-zi))):0<=zi+(zh)\/False:=by omega
theorem wy7 {za zh zo zy:ℤ} (given:((za+zh)=(2*zo+zy))):0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False:=by omega
theorem zdT {zy:ℤ} (given:(zy<=1)):0<=1+((-1)*zy)\/False:=by omega
theorem zdX {zzd:ℤ} (given:(zzd>=0)):0<=zzd\/False:=by omega
theorem wzc {zd zf zo:ℤ} (given:(zo=(2*zd+zf))):0<=zo+((-1)*zf+((-2)*zd))\/False:=by omega
theorem zNF (zR zT zg1 zzd:ℤ):0<=zg1+(zT+(((max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
theorem zfK {zb:ℤ} (given:(zb>=0)):0<=zb\/False:=by omega
theorem wy5 {zg:ℤ} (given:(zg>=0)):0<=zg\/False:=by omega
theorem zKr {zs:ℤ} (given:(zs>=0)):0<=zs\/False:=by omega
theorem zch {zR zY za zg zl zo:ℤ} (given:(2*zY=((((zo+2*zg)-zl)-(2*za))-(4*zR)))):0<=(-2)*za+(zo+(2*zg+((-1)*zl+((-4)*zR+((-2)*zY)))))\/False:=by omega
theorem zfp {zR zZ za zg zo zyy:ℤ} (given:(zZ=((((zo+zg)+zyy)-za)-zR))):0<=za+((-1)*zo+((-1)*zg+(zR+((-1)*zyy+(zZ)))))\/False:=by omega
theorem zfJ {zy:ℤ} (given:(zy>=0)):0<=zy\/False:=by omega
theorem xFQ {zg zg1:ℤ} (given:(zg=zg1)):0<=zg+((-1)*zg1)\/False:=by omega
theorem zfS (za:ℤ):0<=1+((-1)*za+(2*(za/2)))\/False:=by omega
theorem zcs {zi:ℤ} (given:(zi>=0)):0<=zi\/False:=by omega
theorem zd8 {za zz:ℤ} (given:(zz=(za%2))):0<=(-1)*zz+(za+((-2)*(za/2)))\/False:=by omega
theorem wz7 {za:ℤ} (given:(za>=0)):0<=za\/False:=by omega
theorem wyX {zH:ℤ} (given:(zH>=0)):0<=zH\/False:=by omega
theorem zal {zm:ℤ} (given:(zm>=0)):0<=zm\/False:=by omega
theorem wyA (zm:ℤ):0<=(-1)*zm+(2*(((zm+1)/2)))\/False:=by omega
theorem wyW {zi zk zm:ℤ} (given:(zk>=((2*((zm+1)/2))-(2*zi)))):0<=2*zi+(zk+((-2)*(((zm+1)/2))))\/False:=by omega
theorem zap {zH zR za zk zx:ℤ} (given:(2*zx=(((zk+4*zH)-(2*za))-(4*zR)))):0<=2*za+((-1)*zk+(4*zR+((-4)*zH+2*zx)))\/False:=by omega
theorem ziL {zH zR za zk zx:ℤ} (given:(2*zx=(((zk+4*zH)-(2*za))-(4*zR)))):0<=(-2)*za+(zk+((-4)*zR+(4*zH+((-2)*zx))))\/False:=by omega
theorem xdm {zyy zzd:ℤ} (given:(zyy=zzd)):0<=(-1)*zzd+(zyy)\/False:=by omega
theorem qkc {zf zy:ℤ} (given:(zy=zf)):0<=(-1)*zy+(zf)\/False:=by omega
theorem qyj {zl zo zs:ℤ} (given:(zl<=(2*zs-zo))):0<=(-1)*zo+((-1)*zl+2*zs)\/False:=by omega
theorem wsI {zd zi zzd:ℤ} (given:((-zi)<=(zd+2*zzd))):0<=zi+(2*zzd+(zd))\/False:=by omega
theorem zSK (zR zT:ℤ):0<=zR+((-1)*zT+((-8)*(((zR-zT)/8))))\/False:=by omega
theorem xM9 {za ze zh zi zm zo:ℤ} (given:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/(2*zm<=zh)))):zo+((-2)*(zo/2))<0\/zi<0\/1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)+(zi)\/0<=(-1)+(zo+((-2)*(zo/2)))\/0<=za+((-1)*zm)\/0<=(-2)*zm+(zh)\/False:=by omega
theorem wtY {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=zy+((-1)*((if (zg>0) then 1 else 0)))\/False:=by omega
theorem wyd {zP zd zg zg1 zyy zzd:ℤ} (given:(((2*(zg1+zyy))>=(zP-zd))\/((2*(zg1+zyy))>=(2*(zg+zzd))))):0<=zd+(2*zg1+(2*zyy+((-1)*zP)))\/0<=(-1)*zg+((-1)*zzd+(zg1+(zyy)))\/False:=by omega
theorem wxV {ze zf zg1 zzd:ℤ} (given:((ze>=(zf-(4*zzd)))\/(ze>=(4*(zg1-zzd))))):0<=ze+((-1)*zf+4*zzd)\/0<=ze+(4*zzd+((-4)*zg1))\/False:=by omega
theorem wxK {ze zf zg1 zzd:ℤ} (given:(((zf-(4*zzd))>=ze)\/((zf-(4*zzd))>=(4*(zg1-zzd))))):0<=(-1)*ze+(zf+((-4)*zzd))\/0<=zf+((-4)*zg1)\/False:=by omega
theorem wuV {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)*zf+(((if (zg1>0) then 1 else 0)))\/False:=by omega
theorem zen {zP zd zf zy zyy zzd:ℤ} (given:(((zy-(4*zyy))>=(zf-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))):0<=zy+((-1)*zf+(4*zzd+((-4)*zyy)))\/0<=zy+(4*zzd+(2*zd+((-2)*zP)))\/False:=by omega
theorem zmC {ze zg zy zyy:ℤ} (given:(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(zy-(4*zyy))))):0<=(-1)*ze+(4*zg+((-4)*zyy))\/0<=(-1)*zy+(4*zg)\/False:=by omega
theorem wv6 {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=zf+((-1)*((if (zg1>0) then 1 else 0)))\/False:=by omega
theorem zcb {zR zT zf zg1 zpi zs zzd:ℤ} (given:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\(4*zs<=(max (zpi-(4*zzd)) ((-zf)-(4*zT))))))):0<=(-1)*zs\/0<=(-4)*zs+(((max (zpi-(4*zzd)) ((-zf)-(4*zT)))))\/False:=by omega
theorem ze1 {zP zR zd zg zg1 zl zo zphi:ℤ} (given:((((((-zl)-zo)+2*zg1)-(2*zg))>=(((2*zR+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+2*zg1)-(2*zg))>=2*zphi))):0<=(-1)*zo+((-1)*zl+(zd+(2*zg1+((-2)*zR+((-1)*zP)))))\/0<=(-1)*zo+((-2)*zg+((-1)*zl+(2*zg1+((-2)*zphi))))\/False:=by omega
theorem zcy {zR zT zg1 zphi zzd:ℤ} (given:(((zg1+zT)>=(zzd+zR))\/((zg1+zT)>=zphi))):0<=(-1)*zzd+(zg1+((-1)*zR+(zT)))\/0<=zg1+(zT+((-1)*zphi))\/False:=by omega
theorem wu9 {za zd ze zg1 zi zm zo zyy:ℤ} (given:((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))<=((((((2*(zd+2*zg1))+2*zyy)+za)+ze)-zi)-zm)))):0<=(-1)*zm\/0<=ze+((-1)*zi+(za+((-1)*zm+(2*zd+(4*zg1+(2*zyy+((-1)*((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))))))))\/False:=by omega
theorem wwe {zQ za ze zg zi zm:ℤ} (given:((zg>0)->(((zm+zi)-ze)<=(za+2*zQ)))):0<=(-1)*zg\/0<=ze+((-1)*zi+(za+((-1)*zm+2*zQ)))\/False:=by omega
theorem wxl (zh zi zm ztheta:ℤ):0<=(-1)*((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))\/0<=(-1)*zi+((-1)*zh+(ztheta+((-1)*(((zm+1)/2))+((-1)*((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))))))\/False:=by omega
theorem zbM {zR za zi zm ztheta:ℤ} (given:(((ztheta-zm)<((zm+1)/2))->((((ztheta-zm)-zi)-za)=2*zR))):0<=(-1)*zm+(ztheta+((-1)*(((zm+1)/2))))\/0<=zi+(za+(zm+((-1)*ztheta+2*zR)))\/False:=by omega
theorem wzg {zP zd zf zy zyy zzd:ℤ} (given:(((zf-(4*zzd))>=(zy-(4*zyy)))\/((zf-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))):0<=(-1)*zy+(zf+((-4)*zzd+4*zyy))\/0<=zf+(2*zd+(4*zyy+((-2)*zP)))\/False:=by omega
theorem zeE {zP zT zd zl zo zphi zyy zzd:ℤ} (given:(((((2*zT+zP)-zd)-(2*zyy))>=((((-zl)-zo)+2*zzd)-(2*zyy)))\/((((2*zT+zP)-zd)-(2*zyy))>=2*zphi))):0<=zo+(zl+((-2)*zzd+((-1)*zd+(2*zT+(zP)))))\/0<=(-1)*zd+(2*zT+((-2)*zyy+(zP+((-2)*zphi))))\/False:=by omega
theorem zgH {zP zT zd zl zo zphi zyy zzd:ℤ} (given:((((((-zl)-zo)+2*zzd)-(2*zyy))>=(((2*zT+zP)-zd)-(2*zyy)))\/(((((-zl)-zo)+2*zzd)-(2*zyy))>=2*zphi))):0<=(-1)*zo+((-1)*zl+(2*zzd+(zd+((-2)*zT+((-1)*zP)))))\/0<=(-1)*zo+((-1)*zl+(2*zzd+((-2)*zyy+((-2)*zphi))))\/False:=by omega
theorem zhw (zg zg1:ℤ):0<=(-1)*zg+(((min zg zg1)))\/0<=(-1)*zg1+(((min zg zg1)))\/False:=by omega
theorem wr7 {zg zyy:ℤ} (given:((zg=0)\/(zyy=0))):0<=(-1)*zg\/0<=(-1)*zyy\/False:=by omega
theorem zcx {zP zT zd zl zo zphi zyy zzd:ℤ} (given:((2*zphi>=((((-zl)-zo)+2*zzd)-(2*zyy)))\/(2*zphi>=(((2*zT+zP)-zd)-(2*zyy))))):0<=zo+(zl+((-2)*zzd+(2*zyy+2*zphi)))\/0<=zd+((-2)*zT+(2*zyy+((-1)*zP+2*zphi)))\/False:=by omega
theorem zgs {zP zd zf zy zyy zzd:ℤ} (given:(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zf-(4*zzd))))):0<=(-1)*zy+((-4)*zzd+((-2)*zd+2*zP))\/0<=(-1)*zf+((-2)*zd+((-4)*zyy+2*zP))\/False:=by omega
theorem wzn {zP zd zg zg1 zyy zzd:ℤ} (given:(((2*(zg+zzd))>=(zP-zd))\/((2*(zg+zzd))>=(2*(zg1+zyy))))):0<=2*zg+(2*zzd+(zd+((-1)*zP)))\/0<=zg+(zzd+((-1)*zg1+((-1)*zyy)))\/False:=by omega
theorem zhF {zR zT zg1 zphi zzd:ℤ} (given:(((zzd+zR)>=(zg1+zT))\/((zzd+zR)>=zphi))):0<=zzd+((-1)*zg1+(zR+((-1)*zT)))\/0<=zzd+(zR+((-1)*zphi))\/False:=by omega
theorem wvZ {zR zT zg1 zphi zzd:ℤ} (given:((zphi>=(zzd+zR))\/(zphi>=(zg1+zT)))):0<=(-1)*zzd+((-1)*zR+(zphi))\/0<=(-1)*zg1+((-1)*zT+(zphi))\/False:=by omega
theorem wzh {zP zd zg zg1 zyy zzd:ℤ} (given:(((zP-zd)>=(2*(zg+zzd)))\/((zP-zd)>=(2*(zg1+zyy))))):0<=(-2)*zg+((-2)*zzd+((-1)*zd+(zP)))\/0<=(-1)*zd+((-2)*zg1+((-2)*zyy+(zP)))\/False:=by omega
theorem wwf (zphi:ℤ):0<=(-1)*((max 0 (-zphi)))\/0<=(-1)*zphi+((-1)*((max 0 (-zphi))))\/False:=by omega
theorem zDf (zg zg1:ℤ):0<=zg1+((-1)*((min zg zg1)))\/False:=by omega
theorem wv5 {zH ze:ℤ} (given:(zH<=ze)):0<=ze+((-1)*zH)\/False:=by omega
theorem zrK (zh zi zm ztheta:ℤ):0<=zi+(zh+((-1)*ztheta+((((zm+1)/2))+(((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))))))\/False:=by omega
theorem wwg {zf:ℤ} (given:(zf>=0)):0<=zf\/False:=by omega
theorem wv0 (zphi:ℤ):0<=zphi+(((max 0 (-zphi))))\/False:=by omega
theorem wxM {zP zd:ℤ} (given:(zP>=zd)):0<=(-1)*zd+(zP)\/False:=by omega
theorem wxA {zphi zs:ℤ} (given:(zs=(max 0 (-zphi)))):0<=zs+((-1)*((max 0 (-zphi))))\/False:=by omega
theorem wyc (za:ℤ):0<=za+((-2)*(za/2))\/False:=by omega
theorem wuX (za ze zi zm:ℤ):0<=((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))\/False:=by omega
theorem xSM (zo:ℤ):0<=zo+((-2)*(zo/2))\/False:=by omega
theorem xUH (zo:ℤ):0<=1+((-1)*zo+(2*(zo/2)))\/False:=by omega
theorem wzf (zh zi zm ztheta:ℤ):0<=1+(((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))+((-2)*((((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))))\/False:=by omega
theorem wzK {zP zR zg zh zi zm ztheta:ℤ} (given:((((zg-zi)-zR)-(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))<=zP)):0<=zi+((-1)*zg+(zR+(zP+(((((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))))))\/False:=by omega
theorem wvi {zH zi:ℤ} (given:((zH+zi)<=1)):0<=1+((-1)*zi+((-1)*zH))\/False:=by omega
theorem wr4 {zyy:ℤ} (given:(zyy>=0)):0<=zyy\/False:=by omega
theorem wt4 {zf:ℤ} (given:(zf<=1)):0<=1+((-1)*zf)\/False:=by omega
theorem wvj {zP zd:ℤ} (given:((zP+zd)>=0)):0<=zd+(zP)\/False:=by omega
theorem wzF {zP za zb zd zi zk zl zo zs zz:ℤ} (given:((((((((((6*zk-(4*zl))-(2*zs))+za)+11*zd)-(4*zo))-zz)+28*zi)-(6*zb))+3*zP)>=0)):0<=28*zi+((-1)*zz+(za+((-4)*zo+(6*zk+((-4)*zl+(11*zd+((-2)*zs+((-6)*zb+3*zP))))))))\/False:=by omega
theorem wwb {zphi zs:ℤ} (given:(zs=(max 0 (-zphi)))):0<=(-1)*zs+(((max 0 (-zphi))))\/False:=by omega
theorem zL0 {zR za zb zk:ℤ} (given:(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0))):(-1)+(za)<0\/0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-2)+(za)\/0<=1+(zk)\/0<=(-3)+((-1)*zk)\/0<=zR\/False:=by omega
theorem zKa {za zb zi zk zm:ℤ} (given:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+2*zi)))):0<=(-1)*zm\/0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-1)+(2*zi+((-1)*zm+(zk)))\/False:=by omega
theorem zJG {za zb zi zk zm:ℤ} (given:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+2*zi)))):za<0\/0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-1)+(za)\/0<=(-1)+(2*zi+((-1)*zm+(zk)))\/False:=by omega
theorem xlZ {zR zT:ℤ} (given:(((zR-zT)%64)=0)):0<=(-1)*zR+(zT+(64*(((zR-zT)/64))))\/False:=by omega
theorem qmE (zR zT:ℤ):0<=zR+((-1)*zT+((-64)*(((zR-zT)/64))))\/False:=by omega
theorem xay (zl:ℤ):0<=zl+((-2)*(zl/2))\/False:=by omega
theorem znD {zb zi:ℤ} (given:(zb<=zi)):0<=zi+((-1)*zb)\/False:=by omega
theorem znS {zP zR zd zg zg1 zl zo zphi:ℤ} (given:((2*zphi>=((((-zl)-zo)+2*zg1)-(2*zg)))\/(2*zphi>=(((2*zR+zP)-zd)-(2*zg))))):0<=zo+(2*zg+(zl+((-2)*zg1+2*zphi)))\/0<=2*zg+(zd+((-2)*zR+((-1)*zP+2*zphi)))\/False:=by omega
theorem qZ3 (zT zphi zzd:ℤ):0<=3+(zzd+(zT+((-1)*zphi+(4*((((zphi-zT)-zzd)/4))))))\/False:=by omega
theorem qAR {zg1 zsec zzd:ℤ} (given:((((zg1-zzd)-((zg1-zzd)%4))+2*zzd)<=zsec)):0<=(-2)*zzd+(zsec+((-4)*(((zg1-zzd)/4))))\/False:=by omega
theorem qx0 (zg1 zzd:ℤ):0<=3+(zzd+((-1)*zg1+(4*(((zg1-zzd)/4)))))\/False:=by omega
theorem xg4 (zg1 zzd:ℤ):0<=(-1)*zzd+(zg1+((-2)*(((zg1-zzd)/2))))\/False:=by omega
theorem qAW {zg1 zsec:ℤ} (given:((zg1-(zg1%4))<=zsec)):0<=(-4)*(zg1/4)+(zsec)\/False:=by omega
theorem qzP (zg1:ℤ):0<=3+((-1)*zg1+(4*(zg1/4)))\/False:=by omega
theorem zDT {ze zo zyy:ℤ} (given:(((ze+zo)+2*zyy)>=0)):0<=ze+(zo+2*zyy)\/False:=by omega
theorem zCQ {zP zd zg zg1:ℤ} (given:((zd+(2*(min zg zg1)))<=zP)):0<=(-1)*zd+(zP+((-2)*((min zg zg1))))\/False:=by omega
theorem zEp (zg zg1:ℤ):0<=zg+((-1)*((min zg zg1)))\/False:=by omega
theorem zDI (zh zi zm ztheta:ℤ):0<=((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))\/False:=by omega
theorem qDJ (zl:ℤ):0<=1+((-1)*zl+(2*(zl/2)))\/False:=by omega
theorem qkH {zY zZ zg zw zx zyy:ℤ} (given:((((-(zx%2))-zY)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))):0<=zx+(zY+(zw+((-2)*(zx/2))))\/0<=zg+((-1)*zyy+(zY+((-1)*zZ+(zw+((-2)*(((zg-zyy)/2)))))))\/False:=by omega
theorem zyP {zP zR zd zg zg1 zl zo zphi:ℤ} (given:(((((2*zR+zP)-zd)-(2*zg))>=((((-zl)-zo)+2*zg1)-(2*zg)))\/((((2*zR+zP)-zd)-(2*zg))>=2*zphi))):0<=zo+(zl+((-1)*zd+((-2)*zg1+(2*zR+(zP)))))\/0<=(-2)*zg+((-1)*zd+(2*zR+(zP+((-2)*zphi))))\/False:=by omega
theorem qnl {zY zZ zg zw zx zyy:ℤ} (given:((((-(zY%2))-zx)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))):0<=zg+((-1)*zyy+(zY+((-1)*zZ+(zw+((-2)*(((zg-zyy)/2)))))))\/0<=zx+(zY+(zw+((-2)*(zY/2))))\/False:=by omega
theorem zUT (zx:ℤ):0<=zx+((-2)*(zx/2))\/False:=by omega
theorem qAk (zY:ℤ):0<=zY+((-2)*(zY/2))\/False:=by omega
theorem zSo {zH zP zR za zb zd zi zk zl zo zs zw zz:ℤ} (given:(((((((((((((38*zk-(21*zl))-(43*zs))+17*za)-(10*zd))+24*zo)-(17*zz))+130*zi)-(8*zb))+38*zP)-(31*zR))+21*zH)+32*zw)>=0)):0<=130*zi+((-17)*zz+(17*za+(24*zo+(38*zk+((-21)*zl+((-10)*zd+((-31)*zR+((-43)*zs+((-8)*zb+(21*zH+(38*zP+32*zw)))))))))))\/False:=by omega
theorem xlt {zH zP zR za zb zi zk zl zo zs zw zz:ℤ} (given:((((((((((((21*zk-(8*zl))-(22*zs))+8*za)+5*zo)-(8*zz))+70*zi)-(13*zb))+10*zP)-(12*zR))+33*zH)+13*zw)>=0)):0<=70*zi+((-8)*zz+(8*za+(5*zo+(21*zk+((-8)*zl+((-12)*zR+((-22)*zs+((-13)*zb+(33*zH+(10*zP+13*zw))))))))))\/False:=by omega
theorem zro (zx:ℤ):0<=1+((-1)*zx+(2*(zx/2)))\/False:=by omega
theorem qyd {zP zR zT za zb zd zi zk zl zs zw zz:ℤ} (given:((((((((((((12*zk-(4*zl))-(10*zs))+za)+4*zd)-zz)+49*zi)-(8*zb))+4*zP)-(2*zR))+zT)+2*zw)>=0)):0<=49*zi+((-1)*zz+(za+(12*zk+((-4)*zl+(4*zd+((-2)*zR+(zT+((-10)*zs+((-8)*zb+(4*zP+2*zw))))))))))\/False:=by omega
theorem zVp (zU zx:ℤ):0<=1+((-1)*zx+((-1)*zU+(2*(((zx+zU)/2)))))\/False:=by omega
theorem zSc {zU zw zx:ℤ} (given:((-((zx+zU)%2))<=zw)):0<=zx+(zU+((-2)*(((zx+zU)/2))+(zw)))\/False:=by omega
theorem zrh (zY:ℤ):0<=1+((-1)*zY+(2*(zY/2)))\/False:=by omega
theorem zrL (zg zyy:ℤ):0<=1+((-1)*zg+(zyy+(2*(((zg-zyy)/2)))))\/False:=by omega
theorem qm0 {zP zR za zb zd zi zk zl zs zw zz:ℤ} (given:(((((((((((7*zk-(3*zl))-(6*zs))+1*za)+3*zd)-(1*zz))+25*zi)-(1*zb))+3*zP)-(2*zR))+2*zw)>=0)):0<=25*zi+((-1)*zz+(za+(7*zk+((-3)*zl+(3*zd+((-2)*zR+((-6)*zs+((-1)*zb+(3*zP+2*zw)))))))))\/False:=by omega
theorem zSx {zP za zb zi zk zl zo zs zw zz:ℤ} (given:((((((((((5*zk-(2*zl))-(4*zs))+za)+zo)-zz)+18*zi)-(4*zb))+2*zP)+2*zw)>=0)):0<=18*zi+((-1)*zz+(za+(zo+(5*zk+((-2)*zl+((-4)*zs+((-4)*zb+(2*zP+2*zw))))))))\/False:=by omega
theorem qgU {zH zP zR zd zi zk zl zo zs zw:ℤ} (given:((((((((((7*zk-(3*zl))-(6*zs))-zd)+2*zo)+24*zi)+3*zP)-(2*zR))+2*zH)+2*zw)>=0)):0<=24*zi+(2*zo+(7*zk+((-3)*zl+((-1)*zd+((-2)*zR+((-6)*zs+(2*zH+(3*zP+2*zw))))))))\/False:=by omega
theorem zTC {zH zP zR za zb zi zk zl zo zs zw zz:ℤ} (given:((((((((((((5*zk-(3*zl))-(6*zs))+4*za)+3*zo)-(4*zz))+20*zi)-(1*zb))+6*zP)-(4*zR))+2*zH)+4*zw)>=0)):0<=20*zi+((-4)*zz+(4*za+(3*zo+(5*zk+((-3)*zl+((-4)*zR+((-6)*zs+((-1)*zb+(2*zH+(6*zP+4*zw))))))))))\/False:=by omega
theorem qit {zR zT:ℤ} (given:(((zR-zT)%8)=0)):0<=(-1)*zR+(zT+(8*(((zR-zT)/8))))\/False:=by omega
theorem zCX (zg zyy:ℤ):0<=zg+((-1)*zyy+((-2)*(((zg-zyy)/2))))\/False:=by omega
theorem qhe (zR zT:ℤ):0<=1+((-1)*zR+(zT+(2*(((zR-zT)/2)))))\/False:=by omega
theorem xpm (zR zT:ℤ):0<=zR+((-1)*zT+((-2)*(((zR-zT)/2))))\/False:=by omega
theorem zIq (zh:ℤ):0<=zh+((-4)*(zh/4))\/False:=by omega
theorem zLq (zh:ℤ):0<=3+((-1)*zh+(4*(zh/4)))\/False:=by omega
theorem qkX {zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:(((((((((((((38*zk-(6*zl))-(44*zs))+10*za)+22*zd)-(4*zo))-(10*zz))+131*zi)-(15*zb))+8*zyy)+6*zP)-(1*zR))+4*zv)>=0)):0<=131*zi+((-10)*zz+(10*za+((-4)*zo+(38*zk+((-6)*zl+(22*zd+((-1)*zR+((-44)*zs+((-15)*zb+(8*zyy+(6*zP+4*zv)))))))))))\/False:=by omega
theorem qlk (zR zT:ℤ):0<=zR+((-1)*zT+((-32)*(((zR-zT)/32))))\/False:=by omega
theorem xfF {zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:((((((((((((4*zk-zl)-(5*zs))+za)+zd)+2*zo)-zz)+16*zi)-(3*zb))+zP)-zR)+(2*(zv+2*zyy)))>=0)):0<=16*zi+((-1)*zz+(za+(2*zo+(4*zk+((-1)*zl+(zd+((-1)*zR+((-5)*zs+((-3)*zb+(4*zyy+(zP+2*zv)))))))))))\/False:=by omega
theorem qkp {zY zZ zg zv zx zyy:ℤ} (given:((((((zg-zyy)-zZ)+zY)-zx)-(zY%2))<=zv)):0<=(-1)*zg+(zyy+(zx+(zZ+(zv+((-2)*(zY/2))))))\/False:=by omega
theorem qnz {zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:((((((((((((74*zk-(8*zl))-(92*zs))+24*za)+38*zd)+6*zo)-(24*zz))+265*zi)-(56*zb))+50*zyy)-(3*zR))+25*zv)>=0)):0<=265*zi+((-24)*zz+(24*za+(6*zo+(74*zk+((-8)*zl+(38*zd+((-3)*zR+((-92)*zs+((-56)*zb+(50*zyy+25*zv))))))))))\/False:=by omega
theorem xjU {zH zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:((((((((((((((67*zk-(11*zl))-(77*zs))+18*za)+38*zd)-(8*zo))-(18*zz))+234*zi)-(54*zb))+10*zyy)+12*zP)-(1*zR))+58*zH)+5*zv)>=0)):0<=234*zi+((-18)*zz+(18*za+((-8)*zo+(67*zk+((-11)*zl+(38*zd+((-1)*zR+((-77)*zs+((-54)*zb+(58*zH+(10*zyy+(12*zP+5*zv))))))))))))\/False:=by omega
theorem qm5 {zg zv zyy:ℤ} (given:(((zg-zyy)-((zg-zyy)%2))<=zv)):0<=(-2)*(((zg-zyy)/2))+(zv)\/False:=by omega
theorem xmp {zP zR za zb zd zi zk zl zs zv zyy zz:ℤ} (given:((((((((((((21*zk-(4*zl))-(24*zs))+4*za)+11*zd)-(4*zz))+74*zi)-(8*zb))+8*zyy)+3*zP)-(2*zR))+4*zv)>=0)):0<=74*zi+((-4)*zz+(4*za+(21*zk+((-4)*zl+(11*zd+((-2)*zR+((-24)*zs+((-8)*zb+(8*zyy+(3*zP+4*zv))))))))))\/False:=by omega
theorem qhy {zZ zg zv zx zyy:ℤ} (given:((((zg-zyy)-zZ)-(zx%2))<=zv)):0<=(-1)*zg+(zyy+(zx+(zZ+(zv+((-2)*(zx/2))))))\/False:=by omega
theorem qAv {zR zT:ℤ} (given:(((zR-zT)%32)=0)):0<=(-1)*zR+(zT+(32*(((zR-zT)/32))))\/False:=by omega
theorem qkU (zU zx:ℤ):0<=zx+(zU+((-2)*(((zx+zU)/2))))\/False:=by omega
theorem qfW {zU zx:ℤ} (given:(((zx+zU)%2)=0)):0<=(-1)*zx+((-1)*zU+(2*(((zx+zU)/2))))\/False:=by omega
theorem xmH {zP zR za zb zd zi zk zl zs zv zyy zz:ℤ} (given:((((((((((((161*zk-(26*zl))-(188*zs))+42*za)+86*zd)-(42*zz))+568*zi)-(68*zb))+68*zyy)+18*zP)-(6*zR))+34*zv)>=0)):0<=568*zi+((-42)*zz+(42*za+(161*zk+((-26)*zl+(86*zd+((-6)*zR+((-188)*zs+((-68)*zb+(68*zyy+(18*zP+34*zv))))))))))\/False:=by omega
theorem qnm (zP zd:ℤ):0<=zd+(zP+((-2)*(((zP+zd)/2))))\/False:=by omega
theorem qiC {zP zd:ℤ} (given:(((zP+zd)%2)=0)):0<=(-1)*zd+((-1)*zP+(2*(((zP+zd)/2))))\/False:=by omega
theorem qXb {za zb zd zi zk zo zs zz:ℤ} (given:((((((((15*zk-(20*zs))+3*za)+6*zd)+2*zo)-zz)+50*zi)-(2*zb))>=0)):0<=50*zi+((-1)*zz+(3*za+(2*zo+(15*zk+(6*zd+((-20)*zs+((-2)*zb)))))))\/False:=by omega
theorem xbl (zR zT:ℤ):0<=zR+((-1)*zT+((-16)*(((zR-zT)/16))))\/False:=by omega
theorem qYf {zU zY zg zw zx zyy:ℤ} (given:(((-(((zx+zY)+(zg-zyy))%2))<=zw)\/(((zU-zY)-((zg-zyy)%2))<=zw))):0<=zg+((-1)*zyy+(zx+(zY+(zw+((-2)*((((zx+zY)+(zg-zyy))/2)))))))\/0<=zg+((-1)*zyy+(zY+((-1)*zU+(zw+((-2)*(((zg-zyy)/2)))))))\/False:=by omega
theorem xfp (zY zg zx zyy:ℤ):0<=1+((-1)*zg+(zyy+((-1)*zx+((-1)*zY+(2*((((zx+zY)+(zg-zyy))/2)))))))\/False:=by omega
noncomputable abbrev xkm (za ze zi zm:ℤ):Prop:=(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0))
abbrev wpy (za zh zo zy:ℤ):Prop:=((za+zh)=(2*zo+zy))
abbrev wpq (zi zk zm:ℤ):Prop:=(zk>=((2*((zm+1)/2))-(2*zi)))
abbrev wqk (zi zl zm ztheta:ℤ):Prop:=(zl<=((max 0 (2*zm-ztheta))+2*zi))
noncomputable abbrev wr8 (zR za zi zm ztheta:ℤ):Prop:=(((ztheta-zm)<((zm+1)/2))->((((ztheta-zm)-zi)-za)=2*zR))
noncomputable abbrev wsa (zR za zi zm ztheta:ℤ):Prop:=(((min ((zm+1)/2) (ztheta-zm))-zi)<=(za+2*zR))
noncomputable abbrev wqt (za ze zh zi zm zpi:ℤ):Prop:=(zpi=(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))
abbrev wsc (zT zpi:ℤ):Prop:=(4*zT>=((-zpi)-1))
noncomputable abbrev wuI (zR zT zf zg1 zpi zs zzd:ℤ):Prop:=((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\(4*zs<=(max (zpi-(4*zzd)) ((-zf)-(4*zT))))))
noncomputable abbrev wqn (ze zf zg zg1 zy:ℤ):Prop:=((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))
abbrev wm6 (zT zi zk:ℤ):Prop:=(((zT+zk)+3*zi)>=0)
abbrev wof (zR ze zpi:ℤ):Prop:=(4*zR>=(((-zpi)-1)+ze))
noncomputable abbrev wmo (zQ zR za ze zg zi zm zo ztheta:ℤ):Prop:=(((((zo+zg)-za)-zR)-(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)
abbrev wmA (zg zyy:ℤ):Prop:=((zg=0)\/(zyy=0))
abbrev wlN (zH zR za zk zx:ℤ):Prop:=(2*zx=(((zk+4*zH)-(2*za))-(4*zR)))
abbrev wlg (zR zY za zg zl zo:ℤ):Prop:=(2*zY=((((zo+2*zg)-zl)-(2*za))-(4*zR)))
abbrev wmH (zR zT zU za zg zo:ℤ):Prop:=(zU=((((zo+2*zg)+zT)-za)-(2*zR)))
abbrev wo7 (zY zx:ℤ):Prop:=((zx>=zY)\/(zx>=0))
abbrev wm5 (zY zx:ℤ):Prop:=((zY>=zx)\/(zY>=0))
abbrev wm4 (zY zx:ℤ):Prop:=((zx<=0)\/(zY<=0))
abbrev wnP (zU zY zZ:ℤ):Prop:=((zU>=zZ)\/(zU>=zY))
abbrev wqg (zU zY zZ:ℤ):Prop:=((zZ>=zU)\/(zZ>=zY))
abbrev wor (zU zY zZ:ℤ):Prop:=((zY>=zU)\/(zY>=zZ))
abbrev wnG (zg1 zzd:ℤ):Prop:=((zg1=0)\/(zzd=0))
abbrev wnI (zd zi zzd:ℤ):Prop:=((-zi)<=(zd+2*zzd))
abbrev wnQ (ze zg zy zyy:ℤ):Prop:=((ze>=(zy-(4*zyy)))\/(ze>=(4*(zg-zyy))))
abbrev wpM (ze zg zy zyy:ℤ):Prop:=(((zy-(4*zyy))>=ze)\/((zy-(4*zyy))>=(4*(zg-zyy))))
abbrev wyS (ze zg zy zyy:ℤ):Prop:=(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(zy-(4*zyy))))
noncomputable abbrev woq (ze zf zg1 zzd:ℤ):Prop:=(((4*(zg1-zzd))>=ze)\/((4*(zg1-zzd))>=(zf-(4*zzd))))
abbrev wqi (zQ za ze zg zi zm:ℤ):Prop:=((zg>0)->(((zm+zi)-ze)<=(za+2*zQ)))
noncomputable abbrev wsj (zP zR zg zh zi zm ztheta:ℤ):Prop:=((((zg-zi)-zR)-(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))<=zP)
abbrev zcn (zP zd zg zg1:ℤ):Prop:=((zd+(2*(min zg zg1)))<=zP)
noncomputable abbrev wsu (zP za zb zd zi zk zl zo zs zz:ℤ):Prop:=((((((((((6*zk-(4*zl))-(2*zs))+za)+11*zd)-(4*zo))-zz)+28*zi)-(6*zb))+3*zP)>=0)
noncomputable abbrev woS (za zd ze zg1 zi zm zo zyy:ℤ):Prop:=((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))<=((((((2*(zd+2*zg1))+2*zyy)+za)+ze)-zi)-zm)))
abbrev wq1 (ze zf zg1 zzd:ℤ):Prop:=((ze>=(zf-(4*zzd)))\/(ze>=(4*(zg1-zzd))))
noncomputable abbrev wpP (ze zf zg1 zzd:ℤ):Prop:=(((zf-(4*zzd))>=ze)\/((zf-(4*zzd))>=(4*(zg1-zzd))))
noncomputable abbrev wtM (zP zd zf zy zyy zzd:ℤ):Prop:=(((zy-(4*zyy))>=(zf-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))
noncomputable abbrev wsh (zP zd zf zy zyy zzd:ℤ):Prop:=(((zf-(4*zzd))>=(zy-(4*zyy)))\/((zf-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))
noncomputable abbrev wwt (zP zd zf zy zyy zzd:ℤ):Prop:=(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zf-(4*zzd))))
abbrev wpW (zphi zs:ℤ):Prop:=(zs=(max 0 (-zphi)))
abbrev wvq (zR zT zg1 zphi zzd:ℤ):Prop:=(((zzd+zR)>=(zg1+zT))\/((zzd+zR)>=zphi))
abbrev wtO (zR zT zg1 zphi zzd:ℤ):Prop:=(((zg1+zT)>=(zzd+zR))\/((zg1+zT)>=zphi))
abbrev wpU (zR zT zg1 zphi zzd:ℤ):Prop:=((zphi>=(zzd+zR))\/(zphi>=(zg1+zT)))
noncomputable abbrev wvb (zP zT zd zl zo zphi zyy zzd:ℤ):Prop:=((((((-zl)-zo)+2*zzd)-(2*zyy))>=(((2*zT+zP)-zd)-(2*zyy)))\/(((((-zl)-zo)+2*zzd)-(2*zyy))>=2*zphi))
noncomputable abbrev wtH (zP zT zd zl zo zphi zyy zzd:ℤ):Prop:=(((((2*zT+zP)-zd)-(2*zyy))>=((((-zl)-zo)+2*zzd)-(2*zyy)))\/((((2*zT+zP)-zd)-(2*zyy))>=2*zphi))
noncomputable abbrev wse (zP zT zd zl zo zphi zyy zzd:ℤ):Prop:=((2*zphi>=((((-zl)-zo)+2*zzd)-(2*zyy)))\/(2*zphi>=(((2*zT+zP)-zd)-(2*zyy))))
noncomputable abbrev wvh (zP zR zd zg zg1 zl zo zphi:ℤ):Prop:=((((((-zl)-zo)+2*zg1)-(2*zg))>=(((2*zR+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+2*zg1)-(2*zg))>=2*zphi))
noncomputable abbrev wy0 (zP zR zd zg zg1 zl zo zphi:ℤ):Prop:=((2*zphi>=((((-zl)-zo)+2*zg1)-(2*zg)))\/(2*zphi>=(((2*zR+zP)-zd)-(2*zg))))
noncomputable abbrev wq4 (zP zd zg zg1 zyy zzd:ℤ):Prop:=(((zP-zd)>=(2*(zg+zzd)))\/((zP-zd)>=(2*(zg1+zyy))))
noncomputable abbrev wrd (zP zd zg zg1 zyy zzd:ℤ):Prop:=(((2*(zg+zzd))>=(zP-zd))\/((2*(zg+zzd))>=(2*(zg1+zyy))))
noncomputable abbrev wqX (zP zd zg zg1 zyy zzd:ℤ):Prop:=(((2*(zg1+zyy))>=(zP-zd))\/((2*(zg1+zyy))>=(2*(zg+zzd))))
noncomputable abbrev znm (za zb zi zk zm:ℤ):Prop:=(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+2*zi)))
abbrev zsS (zR za zb zk:ℤ):Prop:=(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0))
noncomputable abbrev zcS (zP zR zd zg zg1 zl zo zphi:ℤ):Prop:=(((((2*zR+zP)-zd)-(2*zg))>=((((-zl)-zo)+2*zg1)-(2*zg)))\/((((2*zR+zP)-zd)-(2*zg))>=2*zphi))
noncomputable abbrev zKB (zY zZ zg zw zx zyy:ℤ):Prop:=((((-(zx%2))-zY)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))
noncomputable abbrev zIc (zY zZ zg zw zx zyy:ℤ):Prop:=((((-(zY%2))-zx)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))
noncomputable abbrev zKh (zH zP zR zd zi zk zl zo zs zw:ℤ):Prop:=((((((((((7*zk-(3*zl))-(6*zs))-zd)+2*zo)+24*zi)+3*zP)-(2*zR))+2*zH)+2*zw)>=0)
noncomputable abbrev zWp (zP zR zT za zb zd zi zk zl zs zw zz:ℤ):Prop:=((((((((((((12*zk-(4*zl))-(10*zs))+za)+4*zd)-zz)+49*zi)-(8*zb))+4*zP)-(2*zR))+zT)+2*zw)>=0)
noncomputable abbrev zzB (zP za zb zi zk zl zo zs zw zz:ℤ):Prop:=((((((((((5*zk-(2*zl))-(4*zs))+za)+zo)-zz)+18*zi)-(4*zb))+2*zP)+2*zw)>=0)
noncomputable abbrev zLt (zP zR za zb zd zi zk zl zs zw zz:ℤ):Prop:=(((((((((((7*zk-(3*zl))-(6*zs))+1*za)+3*zd)-(1*zz))+25*zi)-(1*zb))+3*zP)-(2*zR))+2*zw)>=0)
noncomputable abbrev zCl (zH zP zR za zb zi zk zl zo zs zw zz:ℤ):Prop:=((((((((((((5*zk-(3*zl))-(6*zs))+4*za)+3*zo)-(4*zz))+20*zi)-(1*zb))+6*zP)-(4*zR))+2*zH)+4*zw)>=0)
noncomputable abbrev zAr (zH zP zR za zb zd zi zk zl zo zs zw zz:ℤ):Prop:=(((((((((((((38*zk-(21*zl))-(43*zs))+17*za)-(10*zd))+24*zo)-(17*zz))+130*zi)-(8*zb))+38*zP)-(31*zR))+21*zH)+32*zw)>=0)
noncomputable abbrev qwE (zH zP zR za zb zi zk zl zo zs zw zz:ℤ):Prop:=((((((((((((21*zk-(8*zl))-(22*zs))+8*za)+5*zo)-(8*zz))+70*zi)-(13*zb))+10*zP)-(12*zR))+33*zH)+13*zw)>=0)
noncomputable abbrev qc9 (zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=((((((((((((4*zk-zl)-(5*zs))+za)+zd)+2*zo)-zz)+16*zi)-(3*zb))+zP)-zR)+(2*(zv+2*zyy)))>=0)
noncomputable abbrev zI0 (zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=((((((((((((74*zk-(8*zl))-(92*zs))+24*za)+38*zd)+6*zo)-(24*zz))+265*zi)-(56*zb))+50*zyy)-(3*zR))+25*zv)>=0)
noncomputable abbrev qtz (zP zR za zb zd zi zk zl zs zv zyy zz:ℤ):Prop:=((((((((((((21*zk-(4*zl))-(24*zs))+4*za)+11*zd)-(4*zz))+74*zi)-(8*zb))+8*zyy)+3*zP)-(2*zR))+4*zv)>=0)
noncomputable abbrev zLm (zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=(((((((((((((38*zk-(6*zl))-(44*zs))+10*za)+22*zd)-(4*zo))-(10*zz))+131*zi)-(15*zb))+8*zyy)+6*zP)-(1*zR))+4*zv)>=0)
noncomputable abbrev qsA (zH zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=((((((((((((((67*zk-(11*zl))-(77*zs))+18*za)+38*zd)-(8*zo))-(18*zz))+234*zi)-(54*zb))+10*zyy)+12*zP)-(1*zR))+58*zH)+5*zv)>=0)
noncomputable abbrev qru (zP zR za zb zd zi zk zl zs zv zyy zz:ℤ):Prop:=((((((((((((161*zk-(26*zl))-(188*zs))+42*za)+86*zd)-(42*zz))+568*zi)-(68*zb))+68*zyy)+18*zP)-(6*zR))+34*zv)>=0)
end Trace
namespace Native
open uhf CutSumF ubP.Trace75 ue5
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
private abbrev wvE (zg zyy zv:ℤ):Prop:=(((zg-zyy)-((zg-zyy)%2))<=zv)
theorem d1 (zH za zd zi zk zo zs:ℤ) (h:((((((((9*zk-(12*zs))+2*za)-(12*zd))+8*zo)-(12*(za%2)))+40*zi)+144*zH)>=0)):0<=(40*zi+(144*zH+(((-10)*za)+(8*zo+(9*zk+(((-12)*zd)+(((-12)*zs)+(24*(za/2)))))))))\/False:=by omega
theorem d2 (zH zR za zb zd zi zk zl zo zs:ℤ) (h:(((((((((((17*zk-(3*zl))-(16*zs))+5*za)+10*zd)-(5*zo))-(6*(za%2)))+59*zi)-(16*zb))+2*zR)+7*zH)>=0)):0<=(59*zi+(((-16)*zb)+(7*zH+(((-1)*za)+(((-5)*zo)+(17*zk+(((-3)*zl)+(10*zd+(2*zR+(((-16)*zs)+(12*(za/2))))))))))))\/False:=by omega
theorem d3 (zH zR za zb zd zi zk zl zo zs zyy:ℤ) (h:((((((((((((15*zk-(3*zl))-(13*zs))+5*za)+13*zd)-(7*zo))-(3*(za%2)))+50*zi)-(24*zb))+13*zyy)+3*zR)+23*zH)>=0)):0<=(50*zi+(((-24)*zb)+(23*zH+(2*za+(((-7)*zo)+(15*zk+(((-3)*zl)+(13*zd+(3*zR+(((-13)*zs)+(13*zyy+(6*(za/2)))))))))))))\/False:=by omega
theorem d4 (zH zR za zb zd zi zk zl zs:ℤ) (h:((((((((((4*zk-(2*zl))-(1*zs))+2*za)-(3*zd))-(5*(za%2)))+17*zi)-(8*zb))+1*zR)+1*zH)>=0)):0<=(17*zi+(((-8)*zb)+(zH+(((-3)*za)+(4*zk+(((-2)*zl)+(((-3)*zd)+(zR+(((-1)*zs)+(10*(za/2)))))))))))\/False:=by omega
theorem d5 (zH zR za zb zd zi zk zl zo zs:ℤ) (h:(((((((((((4*zk-(2*zl))-zs)+za)+zd)-zo)-(4*(za%2)))+17*zi)-(8*zb))+zR)+4*zH)>=0)):0<=(17*zi+(((-8)*zb)+(4*zH+(((-3)*za)+(((-1)*zo)+(4*zk+(((-2)*zl)+(zd+(zR+(((-1)*zs)+(8*(za/2))))))))))))\/False:=by omega
theorem d8 (za:ℤ):0<=(1+(((-1)*za)+(2*(za/2))))\/False:=by omega
theorem d9 (za:ℤ):0<=(za+((-2)*(za/2)))\/False:=by omega
theorem d12 (zX:ℤ) (h:((zX%4)=0)):0<=(((-1)*zX)+(4*(zX/4)))\/False:=by omega
theorem d13 (zX:ℤ):0<=(zX+((-4)*(zX/4)))\/False:=by omega
theorem d14 (zyy zzd:ℤ) (h:(zyy=zzd)):0<=(zzd+((-1)*zyy))\/False:=by omega
theorem d16 (zl zo zs:ℤ) (h:((zs>0)->(zl=(2*zs-zo)))):0<=((-1)*zs)\/0<=(zo+(zl+((-2)*zs)))\/False:=by omega
theorem d17 (zF zy:ℤ) (h:(zy=zF)):0<=(((-1)*zy)+zF)\/False:=by omega
theorem d18 (zF zy:ℤ) (h:(zy=zF)):0<=(zy+((-1)*zF))\/False:=by omega
theorem d19 (zg zg1:ℤ) (h:(zg=zg1)):0<=(((-1)*zg)+zg1)\/False:=by omega
theorem d20 (zg zg1:ℤ) (h:(zg=zg1)):0<=(zg+((-1)*zg1))\/False:=by omega
theorem d21 (zg1 zzd:ℤ) (h:wkM zg1 zzd):0<=((-1)*zg1)\/0<=((-1)*zzd)\/False:=by unfold wkM at h;omega
theorem d22 (zX zY:ℤ) (h:zr4 zX zY):0<=((-1)*zX)\/0<=((-1)*zY)\/False:=by unfold zr4 at h;omega
theorem d23 (zX zY:ℤ) (h:zr4 zX zY):0<=(((-1)*zX)+zY)\/0<=zY\/False:=by unfold zr4 at h;omega
theorem d24 (zX zY:ℤ) (h:zr4 zX zY):0<=(zX+((-1)*zY))\/0<=zX\/False:=by unfold zr4 at h;omega
theorem d25 (zR zT zU za zg zo:ℤ) (h:ztz zU zo zg zT za zR):0<=(((-1)*za)+(zo+(2*zg+(((-2)*zR)+(zT+((-1)*zU))))))\/False:=by unfold ztz at h;omega
theorem d26 (zR zT zU za zg zo:ℤ) (h:ztz zU zo zg zT za zR):0<=(za+(((-1)*zo)+(((-2)*zg)+(2*zR+(((-1)*zT)+zU)))))\/False:=by unfold ztz at h;omega
theorem d27 (zR zY za zg zl zo:ℤ) (h:zBK zY zo zg zl za zR):0<=(((-2)*za)+(zo+(2*zg+(((-1)*zl)+(((-4)*zR)+((-2)*zY))))))\/False:=by unfold zBK at h;omega
theorem d28 (zR zY za zg zl zo:ℤ) (h:zBK zY zo zg zl za zR):0<=(2*za+(((-1)*zo)+(((-2)*zg)+(zl+(4*zR+2*zY)))))\/False:=by unfold zBK at h;omega
theorem d29 (zH zR zX za zk:ℤ) (h:zA8 zX zk zH za zR):0<=(4*zH+(((-2)*za)+(zk+(((-4)*zR)+((-2)*zX)))))\/False:=by unfold zA8 at h;omega
theorem d30 (zH zR zX za zk:ℤ) (h:zA8 zX zk zH za zR):0<=(((-4)*zH)+(2*za+(((-1)*zk)+(4*zR+2*zX))))\/False:=by unfold zA8 at h;omega
theorem d31 (zR za zb zk:ℤ) (h:(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0))):(1+((-1)*zb))<0\/0<=((-1)*zb)\/0<=((-2)+za)\/((-1)+za)<0\/0<=((-3)+((-1)*zk))\/0<=(1+zk)\/0<=zR\/False:=by omega
theorem d32 (zR ze zpi:ℤ) (h:qbi zpi ze zR):0<=(1+(((-1)*ze)+(4*zR+zpi)))\/False:=by unfold qbi at h;omega
theorem d33 (zT zi zk:ℤ) (h:zHk zT zk zi):0<=(3*zi+(zk+zT))\/False:=by unfold zHk at h;omega
theorem d34 (za zb zi zk zm:ℤ) (h:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+2*zi)))):(1+((-1)*zb))<0\/0<=((-1)*zb)\/0<=((-1)+za)\/za<0\/0<=((-1)+(2*zi+(((-1)*zm)+zk)))\/False:=by omega
theorem d35 (za zb zi zk zm:ℤ) (h:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+2*zi)))):(1+((-1)*zb))<0\/0<=((-1)*zb)\/0<=((-1)*zm)\/0<=((-1)+(2*zi+(((-1)*zm)+zk)))\/False:=by omega
theorem d36 (zF ze zg zg1 zy:ℤ) (h:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))):(1+((-1)*ze))<0\/0<=((-1)*ze)\/0<=(((-1)*zy)+(if (0 < zg) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem d37 (zF ze zg zg1 zy:ℤ) (h:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))):(1+((-1)*ze))<0\/0<=((-1)*ze)\/0<=(zy+((-1)*(if (0 < zg) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem d38 (zg:ℤ):0<=((-1)*zg)\/0<=(1+((-1)*(if (0 < zg) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem d39 (zg:ℤ):0<=((-1)*zg)\/0<=((-1)+(if (0 < zg) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem d40 (zg:ℤ):((-1)*zg)<0\/0<=(if (0 < zg) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem d41 (zg:ℤ):((-1)*zg)<0\/((-1)+(if (0 < zg) then 1 else 0:ℤ))<0\/False:=by split_ifs at * <;> omega
theorem d42 (zg:ℤ) (h:(zg>=0)):0<=zg\/False:=by omega
theorem d43 (zF zR zT zg1 zpi zs zzd:ℤ) (h:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\(4*zs<=(max (zpi-(4*zzd)) ((-zF)-(4*zT))))))):0<=((-1)*zs)\/0<=(((-4)*zs)+(max (zpi-(4*zzd)) ((-zF)-(4*zT))))\/False:=by omega
theorem d44 (zF zR zT zg1 zpi zs zzd:ℤ) (h:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\(4*zs<=(max (zpi-(4*zzd)) ((-zF)-(4*zT))))))):0<=((-1)*zs)\/0<=(((-1)*zs)+(max ((-zzd)-zR) ((-zg1)-zT)))\/False:=by omega
theorem d45 (zF zT zpi zzd:ℤ):0<=(((-4)*zzd)+(zpi+((-1)*(max (zpi-(4*zzd)) ((-zF)-(4*zT))))))\/0<=(((-1)*zF)+(((-4)*zT)+((-1)*(max (zpi-(4*zzd)) ((-zF)-(4*zT))))))\/False:=by omega
theorem d46 (zF zT zpi zzd:ℤ):0<=(zF+(4*zT+(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))\/False:=by omega
theorem d47 (zR zT zg1 zzd:ℤ):0<=(((-1)*zzd)+(((-1)*zR)+((-1)*(max ((-zzd)-zR) ((-zg1)-zT)))))\/0<=(((-1)*zg1)+(((-1)*zT)+((-1)*(max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
theorem d48 (zR zT zg1 zzd:ℤ):0<=(zzd+(zR+(max ((-zzd)-zR) ((-zg1)-zT))))\/False:=by omega
theorem d49 (zT zpi:ℤ) (h:wlq zpi zT):0<=(1+(zpi+4*zT))\/False:=by unfold wlq at h;omega
theorem d50 (za ze zh zi zm zpi:ℤ) (h:zlZ zpi za zi zm ze zh):0<=(((-1)*zpi)+(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))\/False:=by unfold zlZ at h;omega
theorem d51 (za ze zh zi zm:ℤ):0<=(3*zi+(za+((-1)*(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/0<=((max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))+((-1)*(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem d52 (za ze zh zi zm:ℤ):0<=(((-1)*(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))+(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))\/False:=by omega
theorem d53 (za ze zh zi zm:ℤ):0<=(((-3)*zi)+(((-1)*za)+(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem d54 (za ze zh zi zm:ℤ):0<=(((-1)*ze)+(4*zi+(4*zm+((-1)*(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/0<=(2*zi+(2*zm+(za+(((-1)*zh)+((-1)*(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))))\/False:=by omega
theorem d55 (za ze zh zi zm:ℤ):0<=(ze+(((-4)*zi)+(((-4)*zm)+(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by omega
theorem d56 (zQ zR za zg zm zo zth:ℤ) (h:zrv zo zg za zR zth zm zQ):0<=(za+(((-1)*zo)+(((-1)*zg)+(zQ+(zR+(((max 0 ((zth-((zm+1)/2))-za))+1)/2))))))\/False:=by unfold zrv at h;omega
theorem d57 (za zm zth:ℤ):0<=(((-1)*(max 0 ((zth-((zm+1)/2))-za)))+(2*(((max 0 ((zth-((zm+1)/2))-za))+1)/2)))\/False:=by omega
theorem d58 (za zm zth:ℤ):0<=(1+((max 0 ((zth-((zm+1)/2))-za))+((-2)*(((max 0 ((zth-((zm+1)/2))-za))+1)/2))))\/False:=by omega
theorem d59 (za zm zth:ℤ):0<=((-1)*(max 0 ((zth-((zm+1)/2))-za)))\/0<=(((-1)*za)+(zth+(((-1)*((zm+1)/2))+((-1)*(max 0 ((zth-((zm+1)/2))-za))))))\/False:=by omega
theorem d60 (za zm zth:ℤ):0<=(za+(((-1)*zth)+(((zm+1)/2)+(max 0 ((zth-((zm+1)/2))-za)))))\/False:=by omega
theorem d61 (za zm zth:ℤ):0<=(max 0 ((zth-((zm+1)/2))-za))\/False:=by omega
theorem d62 (zR za zi zm zth:ℤ) (h:zFV zm zth zi za zR):0<=(zi+(za+(2*zR+((-1)*(min ((zm+1)/2) (zth-zm))))))\/False:=by unfold zFV at h;omega
theorem d63 (zm zth:ℤ):0<=(((-1)*((zm+1)/2))+(min ((zm+1)/2) (zth-zm)))\/0<=(zm+(((-1)*zth)+(min ((zm+1)/2) (zth-zm))))\/False:=by omega
theorem d64 (zm zth:ℤ):0<=(((-1)*zm)+(zth+((-1)*(min ((zm+1)/2) (zth-zm)))))\/False:=by omega
theorem d65 (zm zth:ℤ):0<=(((zm+1)/2)+((-1)*(min ((zm+1)/2) (zth-zm))))\/False:=by omega
theorem d66 (zR za zi zm zth:ℤ) (h:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=2*zR))):0<=(((-1)*zm)+(zth+((-1)*((zm+1)/2))))\/0<=(((-1)*zi)+(((-1)*zm)+(((-1)*za)+(zth+((-2)*zR)))))\/False:=by omega
theorem d67 (zQ zd zg1:ℤ) (h:wsP zQ zd zg1):0<=(zd+(((-1)*zQ)+2*zg1))\/False:=by unfold wsP at h;omega
theorem d68 (zF zd zo:ℤ) (h:zmx zo zd zF):0<=(((-1)*zo)+(2*zd+zF))\/False:=by unfold zmx at h;omega
theorem d69 (zF zd zo:ℤ) (h:zmx zo zd zF):0<=(zo+(((-2)*zd)+((-1)*zF)))\/False:=by unfold zmx at h;omega
theorem d70 (zzd:ℤ) (h:(zzd>=0)):0<=zzd\/False:=by omega
theorem d71 (zy:ℤ) (h:(zy<=1)):0<=(1+((-1)*zy))\/False:=by omega
theorem d72 (zy:ℤ) (h:(zy>=0)):0<=zy\/False:=by omega
theorem d73 (zi zl zm zth:ℤ) (h:zvc zl zm zth zi):0<=(2*zi+(((-1)*zl)+(max 0 (2*zm-zth))))\/False:=by unfold zvc at h;omega
theorem d74 (zm zth:ℤ):0<=((-1)*(max 0 (2*zm-zth)))\/0<=(2*zm+(((-1)*zth)+((-1)*(max 0 (2*zm-zth)))))\/False:=by omega
theorem d75 (zm zth:ℤ):0<=(((-2)*zm)+(zth+(max 0 (2*zm-zth))))\/False:=by omega
theorem d76 (zm zth:ℤ):0<=(max 0 (2*zm-zth))\/False:=by omega
theorem d77 (zi zk zm:ℤ) (h:zor zm zi zk):0<=(2*zi+(((-2)*((zm+1)/2))+zk))\/False:=by unfold zor at h;omega
theorem d78 (zm:ℤ):0<=(((-1)*zm)+(2*((zm+1)/2)))\/False:=by omega
theorem d79 (zm:ℤ):0<=(1+(zm+((-2)*((zm+1)/2))))\/False:=by omega
theorem d80 (zm zth:ℤ) (h:zoz zm zth):0<=(((-1)*zm)+2*zth)\/False:=by unfold zoz at h;omega
theorem d81 (zm:ℤ) (h:(zm>=0)):0<=zm\/False:=by omega
theorem d82 (zg zo zth:ℤ) (h:wsP zth zo zg):0<=(zo+(((-1)*zth)+2*zg))\/False:=by unfold wsP at h;omega
theorem d83 (zg zo zth:ℤ) (h:wsP zth zo zg):0<=(((-1)*zo)+(zth+((-2)*zg)))\/False:=by unfold wsP at h;omega
theorem d84 (za zh zo zy:ℤ) (h:zmo za zh zo zy):0<=(((-1)*za)+(((-1)*zh)+(2*zo+zy)))\/False:=by unfold zmo at h;omega
theorem d85 (za zh zo zy:ℤ) (h:zmo za zh zo zy):0<=(za+(zh+(((-2)*zo)+((-1)*zy))))\/False:=by unfold zmo at h;omega
theorem d86 (zh zi:ℤ) (h:(zh>=(-zi))):0<=(zi+zh)\/False:=by omega
theorem d87 (za:ℤ) (h:(za>=0)):0<=za\/False:=by omega
theorem d88 (za ze zi zm:ℤ) (h:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0))):0<=((-1)*zm)\/0<=(ze+(((-1)*zi)+(((-1)*zm)+za)))\/0<=(((-1)*ze)+(zi+(zm+(((-1)*za)+(2*((((za+ze)-zi)-zm)/2))))))\/False:=by omega
theorem d89 (za ze zi zm:ℤ):0<=(1+(((-1)*ze)+(zi+(zm+(((-1)*za)+(2*((((za+ze)-zi)-zm)/2)))))))\/False:=by omega
theorem d90 (za ze zi zm:ℤ):0<=(ze+(((-1)*zi)+(((-1)*zm)+(za+((-2)*((((za+ze)-zi)-zm)/2))))))\/False:=by omega
theorem d91 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zH\/((-1)*zH)<0\/((-1)*zi)<0\/False:=by unfold uev at h;omega
theorem d92 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zH\/((-1)*zH)<0\/False:=by unfold uev at h;omega
theorem d93 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zH)\/0<=(1+((-1)*zH))\/False:=by unfold uev at h;omega
theorem d94 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zH)\/0<=(1+((-1)*ze))\/False:=by unfold uev at h;omega
theorem d95 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zH)\/((-1)*ze)<0\/False:=by unfold uev at h;omega
theorem d96 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zb)\/0<=(1+((-1)*zb))\/False:=by unfold uev at h;omega
theorem d97 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zb)\/0<=((-1)*zH)\/False:=by unfold uev at h;omega
theorem d98 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zb)\/((-1)*ze)<0\/False:=by unfold uev at h;omega
theorem d99 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zb)\/((-1)*zi)<0\/False:=by unfold uev at h;omega
theorem d100 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zi\/((-1)*zi)<0\/False:=by unfold uev at h;omega
theorem d101 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zi)\/0<=(1+((-1)*zi))\/False:=by unfold uev at h;omega
theorem d102 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zi)\/0<=((-1)*zH)\/False:=by unfold uev at h;omega
theorem d103 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zi)\/((-1)*ze)<0\/False:=by unfold uev at h;omega
theorem d104 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=ze\/((-1)*ze)<0\/False:=by unfold uev at h;omega
theorem d105 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*ze)\/0<=(1+((-1)*ze))\/False:=by unfold uev at h;omega
theorem d107 (zH zR za zb zd zi zk zl zo zs:ℤ) (h:(((((((((((8*zk-(1*zl))-(8*zs))+3*za)+9*zd)-(4*zo))-(5*(za%2)))+31*zi)-(17*zb))+2*zR)+24*zH)>=0)):0<=(31*zi+(((-17)*zb)+(24*zH+(((-2)*za)+(((-4)*zo)+(8*zk+(((-1)*zl)+(9*zd+(2*zR+(((-8)*zs)+(10*(za/2))))))))))))\/False:=by omega
theorem d109 (zH za zd zi zk zl zo zs:ℤ) (h:(((((((((9*zk-zl)-(10*zs))+2*za)+4*zd)-zo)-(3*(za%2)))+31*zi)+3*zH)>=0)):0<=(31*zi+(3*zH+(((-1)*za)+(((-1)*zo)+(9*zk+(((-1)*zl)+(4*zd+(((-10)*zs)+(6*(za/2))))))))))\/False:=by omega
theorem d110 (zY:ℤ) (h:((zY%4)=0)):0<=(((-1)*zY)+(4*(zY/4)))\/False:=by omega
theorem d111 (zY:ℤ):0<=(zY+((-4)*(zY/4)))\/False:=by omega
theorem d112 (za zb zd zi zk zo zs:ℤ) (h:((((((((15*zk-(20*zs))+3*za)+6*zd)+2*zo)-(za%2))+50*zi)-(2*zb))>=0)):0<=(50*zi+(((-2)*zb)+(2*za+(2*zo+(15*zk+(6*zd+(((-20)*zs)+(2*(za/2)))))))))\/False:=by omega
theorem d113 (zyy zzd:ℤ) (h:(zyy=zzd)):0<=(((-1)*zzd)+zyy)\/False:=by omega
theorem d114 (zl zo zs:ℤ) (h:(zl<=(2*zs-zo))):0<=(((-1)*zo)+(((-1)*zl)+2*zs))\/False:=by omega
theorem d115 (zU zY zZz:ℤ) (h:zqB zU zZz zY):0<=(zY+((-1)*zU))\/0<=(zY+((-1)*zZz))\/False:=by unfold zqB at h;omega
theorem d116 (zU zY zZz:ℤ) (h:zqB zU zZz zY):0<=(((-1)*zU)+zZz)\/0<=(((-1)*zY)+zZz)\/False:=by unfold zqB at h;omega
theorem d117 (zU zY zZz:ℤ) (h:zqB zU zZz zY):0<=(zU+((-1)*zZz))\/0<=(((-1)*zY)+zU)\/False:=by unfold zqB at h;omega
theorem d118 (zR zZz za zg zo zyy:ℤ) (h:zuJ zZz zo zg zyy za zR):0<=(((-1)*za)+(zo+(zg+(((-1)*zR)+(zyy+((-1)*zZz))))))\/False:=by unfold zuJ at h;omega
theorem d119 (zR zZz za zg zo zyy:ℤ) (h:zuJ zZz zo zg zyy za zR):0<=(za+(((-1)*zo)+(((-1)*zg)+(zR+(((-1)*zyy)+zZz)))))\/False:=by unfold zuJ at h;omega
theorem d120 (zg zyy:ℤ) (h:wkM zg zyy):0<=((-1)*zg)\/0<=((-1)*zyy)\/False:=by unfold wkM at h;omega
theorem d121 (zF zT zpi zzd:ℤ):0<=(4*zzd+(((-1)*zpi)+(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))\/False:=by omega
theorem d122 (zR zT zg1 zzd:ℤ):0<=(zg1+(zT+(max ((-zzd)-zR) ((-zg1)-zT))))\/False:=by omega
theorem d123 (za ze zh zi zm zpi:ℤ) (h:zlZ zpi za zi zm ze zh):0<=(zpi+((-1)*(max (za+3*zi) (max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))\/False:=by unfold zlZ at h;omega
theorem d124 (zQ zd zg1:ℤ) (h:wsP zQ zd zg1):0<=(((-1)*zd)+(zQ+((-2)*zg1)))\/False:=by unfold wsP at h;omega
theorem d125 (zF zd zo:ℤ) (h:zmx zo zd zF):0<=(((-1)*zo)+(zF+2*zd))\/False:=by unfold zmx at h;omega
theorem d126 (zF zd zo:ℤ) (h:zmx zo zd zF):0<=(zo+(((-1)*zF)+((-2)*zd)))\/False:=by unfold zmx at h;omega
theorem d127 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zH\/((-1)*zH)<0\/((-1)*zb)<0\/False:=by unfold uev at h;omega
theorem d128 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zb\/((-1)*zi)<0\/False:=by unfold uev at h;omega
theorem d129 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zb\/((-1)*zb)<0\/False:=by unfold uev at h;omega
theorem d130 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zi\/0<=((-1)*zH)\/False:=by unfold uev at h;omega
theorem d131 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zi)\/0<=(1+((-1)*ze))\/False:=by unfold uev at h;omega
theorem d132 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zi)\/0<=zH\/False:=by unfold uev at h;omega
theorem d153 (zg zyy:ℤ):0<=(3+(((-1)*zg)+(zyy+(4*((zg-zyy)/4)))))\/False:=by omega
theorem d154 (zg zyy:ℤ):0<=(zg+(((-1)*zyy)+((-4)*((zg-zyy)/4))))\/False:=by omega
theorem d155 (zR zT:ℤ) (h:(((zR-zT)%8)=0)):0<=(((-1)*zR)+(zT+(8*((zR-zT)/8))))\/False:=by omega
theorem d156 (zR zT:ℤ):0<=(zR+(((-1)*zT)+((-8)*((zR-zT)/8))))\/False:=by omega
theorem d157 (za ze zi zm zth:ℤ):0<=((-1)*(max 0 ((((zth-((zm+1)/2))-za)-ze)+zi)))\/0<=(((-1)*ze)+(zi+(((-1)*za)+(zth+(((-1)*((zm+1)/2))+((-1)*(max 0 ((((zth-((zm+1)/2))-za)-ze)+zi))))))))\/False:=by omega
theorem d158 (za ze zi zm zth:ℤ):0<=(ze+(((-1)*zi)+(za+(((-1)*zth)+(((zm+1)/2)+(max 0 ((((zth-((zm+1)/2))-za)-ze)+zi)))))))\/False:=by omega
theorem d159 (zs:ℤ) (h:(zs>=0)):0<=zs\/False:=by omega
theorem d160 (zF zl:ℤ) (h:((zl%2)=zF)):0<=(((-1)*zl)+(zF+(2*(zl/2))))\/False:=by omega
theorem d161 (zF zl:ℤ) (h:((zl%2)=zF)):0<=(zl+(((-1)*zF)+((-2)*(zl/2))))\/False:=by omega
theorem d164 (zF ze zg zg1 zy:ℤ) (h:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))):(1+((-1)*ze))<0\/0<=((-1)*ze)\/0<=(((-1)*zF)+(if (0 < zg1) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem d165 (zF ze zg zg1 zy:ℤ) (h:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))):(1+((-1)*ze))<0\/0<=((-1)*ze)\/0<=(zF+((-1)*(if (0 < zg1) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem d166 (zg1:ℤ):0<=((-1)*zg1)\/0<=(1+((-1)*(if (0 < zg1) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem d167 (zg1:ℤ):0<=((-1)*zg1)\/0<=((-1)+(if (0 < zg1) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem d168 (zg1:ℤ):((-1)*zg1)<0\/0<=(if (0 < zg1) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem d169 (zg1:ℤ):((-1)*zg1)<0\/((-1)+(if (0 < zg1) then 1 else 0:ℤ))<0\/False:=by split_ifs at * <;> omega
theorem d170 (zg1:ℤ) (h:(zg1>=0)):0<=zg1\/False:=by omega
theorem d171 (za ze zh zi zm:ℤ):0<=(((-2)*zi)+(((-2)*zm)+(((-1)*za)+(zh+(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/False:=by omega
theorem d172 (zR za zi zm zth:ℤ) (h:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=2*zR))):0<=(((-1)*zm)+(zth+((-1)*((zm+1)/2))))\/0<=(zi+(zm+(za+(((-1)*zth)+2*zR))))\/False:=by omega
theorem d174 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zi)\/0<=((-1)*zH)\/((-1)*zb)<0\/False:=by unfold uev at h;omega
theorem d176 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*ze)\/0<=zb\/((-1)*zb)<0\/False:=by unfold uev at h;omega
theorem d177 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zb\/0<=((-1)*zH)\/False:=by unfold uev at h;omega
theorem d178 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zb\/((-1)*ze)<0\/False:=by unfold uev at h;omega
theorem d179 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zb)\/0<=(1+((-1)*ze))\/False:=by unfold uev at h;omega
theorem d180 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*zb)\/0<=zH\/False:=by unfold uev at h;omega
theorem d181 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=zi\/((-1)*ze)<0\/False:=by unfold uev at h;omega
theorem d191 (zR zT:ℤ) (h:(((zR-zT)%2)=0)):0<=(((-1)*zR)+(zT+(2*((zR-zT)/2))))\/False:=by omega
theorem d196 (zQ zR za ze zg zi zm zo zth:ℤ) (h:zTW zo zg za zR zth zm ze zi zQ):0<=(za+(((-1)*zo)+(((-1)*zg)+(zQ+(zR+(((max 0 ((((zth-((zm+1)/2))-za)-ze)+zi))+1)/2))))))\/False:=by unfold zTW at h;omega
theorem d197 (za ze zi zm zth:ℤ):0<=(1+((max 0 ((((zth-((zm+1)/2))-za)-ze)+zi))+((-2)*(((max 0 ((((zth-((zm+1)/2))-za)-ze)+zi))+1)/2))))\/False:=by omega
theorem d205 (zR zT:ℤ):0<=(7+(((-1)*zR)+(zT+(8*((zR-zT)/8)))))\/False:=by omega
theorem d206 (zR zT:ℤ) (h:(((zR-zT)%4)=0)):0<=(((-1)*zR)+(zT+(4*((zR-zT)/4))))\/False:=by omega
theorem d207 (zR zT:ℤ):0<=(zR+(((-1)*zT)+((-4)*((zR-zT)/4))))\/False:=by omega
theorem d214 (zU zY zZz:ℤ) (h:zqB zU zZz zY):0<=(((-1)*zU)+zY)\/0<=(((-1)*zZz)+zY)\/False:=by unfold zqB at h;omega
theorem d215 (zU zY zZz:ℤ) (h:zqB zU zZz zY):0<=(zU+((-1)*zZz))\/0<=(zU+((-1)*zY))\/False:=by unfold zqB at h;omega
theorem d216 (zR zZz za zg zo zyy:ℤ) (h:zuJ zZz zo zg zyy za zR):0<=(za+(((-1)*zo)+(((-1)*zg)+(zR+(zZz+((-1)*zyy))))))\/False:=by unfold zuJ at h;omega
theorem d218 (za ze zi zm zth:ℤ):0<=(max 0 ((((zth-((zm+1)/2))-za)-ze)+zi))\/False:=by omega
theorem d223 (zX:ℤ):0<=(1+(((-1)*zX)+(2*(zX/2))))\/False:=by omega
theorem d224 (zX:ℤ):0<=(zX+((-2)*(zX/2)))\/False:=by omega
theorem d228 (za ze zh zi zm:ℤ):0<=(((-1)*ze)+(4*zi+(4*zm+((-1)*(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/0<=(2*zi+(za+(((-1)*zh)+(2*zm+((-1)*(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh)))))))\/False:=by omega
theorem d229 (za ze zh zi zm:ℤ):0<=(((-2)*zi)+(((-1)*za)+(zh+(((-2)*zm)+(max ((4*zm+4*zi)-ze) (((2*zm+za)+2*zi)-zh))))))\/False:=by omega
theorem d230 (zm zth:ℤ):0<=((-1)*(max 0 (2*zm-zth)))\/0<=(((-1)*zth)+(2*zm+((-1)*(max 0 (2*zm-zth)))))\/False:=by omega
theorem d231 (zm zth:ℤ):0<=(zth+(((-2)*zm)+(max 0 (2*zm-zth))))\/False:=by omega
theorem d233 (zg1 zsec:ℤ) (h:((zg1-(zg1%4))<=zsec)):0<=(((-4)*(zg1/4))+zsec)\/False:=by omega
theorem d234 (zg1:ℤ):0<=(3+(((-1)*zg1)+(4*(zg1/4))))\/False:=by omega
theorem d237 (zg1 zzd:ℤ) (h:(((zg1-zzd)%2)=0)):0<=(((-1)*zg1)+(zzd+(2*((zg1-zzd)/2))))\/False:=by omega
theorem d238 (zg1 zzd:ℤ):0<=(zg1+(((-1)*zzd)+((-2)*((zg1-zzd)/2))))\/False:=by omega
theorem d239 (zP zd zg zg1:ℤ) (h:qDH zd zg zg1 zP):0<=(((-1)*zd)+(zP+((-2)*(min zg zg1))))\/False:=by unfold qDH at h;omega
theorem d240 (zg zg1:ℤ):0<=(((-1)*zg)+(min zg zg1))\/0<=(((-1)*zg1)+(min zg zg1))\/False:=by omega
theorem d241 (zP zR zg zh zi zm zth:ℤ) (h:qlA zg zi zR zth zm zh zP):0<=(zi+(((-1)*zg)+(zR+((((max 0 (((zth-((zm+1)/2))-zh)-zi))+1)/2)+zP))))\/False:=by unfold qlA at h;omega
theorem d242 (zh zi zm zth:ℤ):0<=(1+((max 0 (((zth-((zm+1)/2))-zh)-zi))+((-2)*(((max 0 (((zth-((zm+1)/2))-zh)-zi))+1)/2))))\/False:=by omega
theorem d243 (zh zi zm zth:ℤ):0<=((-1)*(max 0 (((zth-((zm+1)/2))-zh)-zi)))\/0<=(((-1)*zi)+(((-1)*zh)+(zth+(((-1)*((zm+1)/2))+((-1)*(max 0 (((zth-((zm+1)/2))-zh)-zi)))))))\/False:=by omega
theorem d244 (zg1 zzd:ℤ) (h:wkM zg1 zzd):0<=((-1)*zg1)\/0<=zzd\/False:=by unfold wkM at h;omega
theorem d245 (zR zT zU za zg zo:ℤ) (h:ztz zU zo zg zT za zR):0<=(((-1)*za)+(zo+(2*zg+(((-2)*zR)+(((-1)*zU)+zT)))))\/False:=by unfold ztz at h;omega
theorem d246 (zR zT zU za zg zo:ℤ) (h:ztz zU zo zg zT za zR):0<=(za+(((-1)*zo)+(((-2)*zg)+(2*zR+(zU+((-1)*zT))))))\/False:=by unfold ztz at h;omega
theorem d247 (zyy:ℤ) (h:(zyy>=0)):0<=zyy\/False:=by omega
theorem d248 (zQ za ze zg zi zm:ℤ) (h:((zg>0)->(((zm+zi)-ze)<=(za+2*zQ)))):0<=((-1)*zg)\/0<=(ze+(((-1)*zi)+(za+(((-1)*zm)+2*zQ))))\/False:=by omega
theorem d249 (zR za zi zm zth:ℤ) (h:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=2*zR))):0<=(zth+(((-1)*zm)+((-1)*((zm+1)/2))))\/0<=(zi+(za+(((-1)*zth)+(zm+2*zR))))\/False:=by omega
theorem d250 (zR za zi zm zth:ℤ) (h:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=2*zR))):0<=(zth+(((-1)*zm)+((-1)*((zm+1)/2))))\/0<=(((-1)*zi)+(((-1)*za)+(zth+(((-1)*zm)+((-2)*zR)))))\/False:=by omega
theorem d251 (zF:ℤ) (h:(zF>=0)):0<=zF\/False:=by omega
theorem d252 (zm zth:ℤ) (h:zoz zm zth):0<=(2*zth+((-1)*zm))\/False:=by unfold zoz at h;omega
theorem d254 (zR zT:ℤ) (h:(((zR-zT)%64)=0)):0<=(((-1)*zR)+(zT+(64*((zR-zT)/64))))\/False:=by omega
theorem d255 (zR zT:ℤ):0<=(zR+(((-1)*zT)+((-64)*((zR-zT)/64))))\/False:=by omega
theorem d256 (zR zT zg1 zs zzd:ℤ) (h:qWP zzd zR zg1 zT zs):0<=(((-1)*zzd)+(zg1+(((-1)*zR)+zT)))\/0<=(((-1)*zs)+(max 0 (-(min (zzd+zR) (zg1+zT)))))\/False:=by unfold qWP at h;omega
theorem d257 (zR zT zg1 zs zzd:ℤ) (h:qWP zzd zR zg1 zT zs):0<=(((-1)*zzd)+(zg1+(((-1)*zR)+zT)))\/0<=(zs+((-1)*(max 0 (-(min (zzd+zR) (zg1+zT))))))\/False:=by unfold qWP at h;omega
theorem d258 (zR zT zg1 zs zzd:ℤ) (h:qWP zzd zR zg1 zT zs):0<=(zzd+(((-1)*zg1)+(zR+((-1)*zT))))\/0<=(((-1)*zs)+(max 0 (-(min (zzd+zR) (zg1+zT)))))\/False:=by unfold qWP at h;omega
theorem d259 (zR zT zg1 zs zzd:ℤ) (h:qWP zzd zR zg1 zT zs):0<=(zzd+(((-1)*zg1)+(zR+((-1)*zT))))\/0<=(zs+((-1)*(max 0 (-(min (zzd+zR) (zg1+zT))))))\/False:=by unfold qWP at h;omega
theorem d260 (zR zT zg1 zzd:ℤ):0<=((-1)*(max 0 (-(min (zzd+zR) (zg1+zT)))))\/0<=(((-1)*(min (zzd+zR) (zg1+zT)))+((-1)*(max 0 (-(min (zzd+zR) (zg1+zT))))))\/False:=by omega
theorem d261 (zR zT zg1 zzd:ℤ):0<=((min (zzd+zR) (zg1+zT))+(max 0 (-(min (zzd+zR) (zg1+zT)))))\/False:=by omega
theorem d262 (zR zT zg1 zzd:ℤ):0<=(max 0 (-(min (zzd+zR) (zg1+zT))))\/False:=by omega
theorem d263 (zR zT zg1 zzd:ℤ):0<=(((-1)*zzd)+(((-1)*zR)+(min (zzd+zR) (zg1+zT))))\/0<=(((-1)*zg1)+(((-1)*zT)+(min (zzd+zR) (zg1+zT))))\/False:=by omega
theorem d264 (zR zT zg1 zzd:ℤ):0<=(zg1+(zT+((-1)*(min (zzd+zR) (zg1+zT)))))\/False:=by omega
theorem d265 (zR zT zg1 zzd:ℤ):0<=(zzd+(zR+((-1)*(min (zzd+zR) (zg1+zT)))))\/False:=by omega
theorem d266 (zP zd zg zg1 zyy zzd:ℤ) (h:qen zP zd zg zzd zg1 zyy):0<=(zd+(2*zg1+(2*zyy+((-1)*zP))))\/0<=(((-1)*zg)+(((-1)*zzd)+(zg1+zyy)))\/False:=by unfold qen at h;omega
theorem d267 (zP zd zg zg1 zyy zzd:ℤ) (h:qen zP zd zg zzd zg1 zyy):0<=(2*zg+(2*zzd+(zd+((-1)*zP))))\/0<=(zg+(zzd+(((-1)*zg1)+((-1)*zyy))))\/False:=by unfold qen at h;omega
theorem d268 (zP zd zg zg1 zyy zzd:ℤ) (h:qen zP zd zg zzd zg1 zyy):0<=(((-2)*zg)+(((-2)*zzd)+(((-1)*zd)+zP)))\/0<=(((-1)*zd)+(((-2)*zg1)+(((-2)*zyy)+zP)))\/False:=by unfold qen at h;omega
theorem d269 (zH zP zR za zb zi zk zl zo zs zw:ℤ) (h:((((((((((((21*zk-(8*zl))-(22*zs))+8*za)+5*zo)-(8*(za%2)))+70*zi)-(13*zb))+10*zP)-(12*zR))+33*zH)+13*zw)>=0)):0<=(70*zi+(((-13)*zb)+(33*zH+(5*zo+(21*zk+(((-8)*zl)+(((-12)*zR)+(((-22)*zs)+(10*zP+((16*(za/2))+13*zw))))))))))\/False:=by omega
theorem d270 (zH zP zR za zb zi zk zl zo zs zw:ℤ) (h:((((((((((((5*zk-(3*zl))-(6*zs))+4*za)+3*zo)-(4*(za%2)))+20*zi)-(1*zb))+6*zP)-(4*zR))+2*zH)+4*zw)>=0)):0<=(20*zi+(((-1)*zb)+(2*zH+(3*zo+(5*zk+(((-3)*zl)+(((-4)*zR)+(((-6)*zs)+(6*zP+((8*(za/2))+4*zw))))))))))\/False:=by omega
theorem d271 (zP zR za zb zd zi zk zl zs zw:ℤ) (h:(((((((((((7*zk-(3*zl))-(6*zs))+1*za)+3*zd)-(1*(za%2)))+25*zi)-(1*zb))+3*zP)-(2*zR))+2*zw)>=0)):0<=(25*zi+(((-1)*zb)+(7*zk+(((-3)*zl)+(3*zd+(((-2)*zR)+(((-6)*zs)+(3*zP+((2*(za/2))+2*zw)))))))))\/False:=by omega
theorem d272 (zP za zb zi zk zl zo zs zw:ℤ) (h:((((((((((5*zk-(2*zl))-(4*zs))+za)+zo)-(za%2))+18*zi)-(4*zb))+2*zP)+2*zw)>=0)):0<=(18*zi+(((-4)*zb)+(zo+(5*zk+(((-2)*zl)+(((-4)*zs)+(2*zP+((2*(za/2))+2*zw))))))))\/False:=by omega
theorem d273 (zH zP zR za zb zd zi zk zl zo zs zw:ℤ) (h:(((((((((((((38*zk-(21*zl))-(43*zs))+17*za)-(10*zd))+24*zo)-(17*(za%2)))+130*zi)-(8*zb))+38*zP)-(31*zR))+21*zH)+32*zw)>=0)):0<=(130*zi+(((-8)*zb)+(21*zH+(24*zo+(38*zk+(((-21)*zl)+(((-10)*zd)+(((-31)*zR)+(((-43)*zs)+(38*zP+((34*(za/2))+32*zw)))))))))))\/False:=by omega
theorem d274 (zP zR zT za zb zd zi zk zl zs zw:ℤ) (h:((((((((((((12*zk-(4*zl))-(10*zs))+za)+4*zd)-(za%2))+49*zi)-(8*zb))+4*zP)-(2*zR))+zT)+2*zw)>=0)):0<=(49*zi+(((-8)*zb)+(12*zk+(((-4)*zl)+(4*zd+(((-2)*zR)+(zT+(((-10)*zs)+(4*zP+((2*(za/2))+2*zw))))))))))\/False:=by omega
theorem d275 (zH zP zR zd zi zk zl zo zs zw:ℤ) (h:jCX zk zl zs zd zo zi zP zR zH zw):0<=(24*zi+(2*zH+(2*zo+(7*zk+(((-3)*zl)+(((-1)*zd)+(((-2)*zR)+(((-6)*zs)+(3*zP+2*zw)))))))))\/False:=by unfold jCX at h;omega
theorem d276 (zX zY zZz zg zw zyy:ℤ) (h:((((-(zY%2))-zX)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw))):0<=(zX+(zY+(zw+((-2)*(zY/2)))))\/0<=(zg+(((-1)*zyy)+(zY+(((-1)*zZz)+(zw+((-2)*((zg-zyy)/2)))))))\/False:=by omega
theorem d277 (zY:ℤ):0<=(1+(((-1)*zY)+(2*(zY/2))))\/False:=by omega
theorem d278 (zY:ℤ):0<=(zY+((-2)*(zY/2)))\/False:=by omega
theorem d279 (zX zY zZz zg zw zyy:ℤ) (h:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw))):0<=(zX+(zY+(zw+((-2)*(zX/2)))))\/0<=(zg+(((-1)*zyy)+(zY+(((-1)*zZz)+(zw+((-2)*((zg-zyy)/2)))))))\/False:=by omega
theorem d280 (zg zyy:ℤ):0<=(1+(((-1)*zg)+(zyy+(2*((zg-zyy)/2)))))\/False:=by omega
theorem d281 (zg zyy:ℤ):0<=(zg+(((-1)*zyy)+((-2)*((zg-zyy)/2))))\/False:=by omega
theorem d282 (zU zX zw:ℤ) (h:((-((zX+zU)%2))<=zw)):0<=(zX+(zU+(((-2)*((zX+zU)/2))+zw)))\/False:=by omega
theorem d283 (zU zX:ℤ):0<=(1+(((-1)*zX)+(((-1)*zU)+(2*((zX+zU)/2)))))\/False:=by omega
theorem d286 (zP za zb zd zi zk zl zo zs:ℤ) (h:((((((((((6*zk-(4*zl))-(2*zs))+za)+11*zd)-(4*zo))-(za%2))+28*zi)-(6*zb))+3*zP)>=0)):0<=(28*zi+(((-6)*zb)+(((-4)*zo)+(6*zk+(((-4)*zl)+(11*zd+(((-2)*zs)+(3*zP+(2*(za/2))))))))))\/False:=by omega
theorem d287 (zg zg1:ℤ):0<=(zg1+((-1)*(min zg zg1)))\/False:=by omega
theorem d288 (zg zg1:ℤ):0<=(zg+((-1)*(min zg zg1)))\/False:=by omega
theorem d289 (zP zd:ℤ) (h:((zP+zd)>=0)):0<=(zd+zP)\/False:=by omega
theorem d290 (zP zd:ℤ) (h:(zd<=zP)):0<=(((-1)*zd)+zP)\/False:=by omega
theorem d292 (zo:ℤ):0<=(1+(((-1)*zo)+(2*(zo/2))))\/False:=by omega
theorem d293 (zo:ℤ):0<=(zo+((-2)*(zo/2)))\/False:=by omega
theorem d294 (zQ za ze zg zi zm:ℤ) (h:((zg>0)->(((zm+zi)-ze)<=(za+2*zQ)))):0<=((-1)*zg)\/0<=(ze+(((-1)*zi)+(((-1)*zm)+(za+2*zQ))))\/False:=by omega
theorem d295 (zF:ℤ) (h:(zF<=1)):0<=(1+((-1)*zF))\/False:=by omega
theorem d296 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*ze)\/0<=zi\/((-1)*zi)<0\/False:=by unfold uev at h;omega
theorem d299 (za zd ze zg1 zi zm zo zyy zzd:ℤ) (h:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+2*zyy)+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))):0<=((-1)*zm)\/0<=(ze+(((-1)*zi)+(za+(((-1)*zm)+(2*zd+(4*zg1+(2*zyy+((-1)*(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))))))))\/False:=by omega
theorem d300 (za ze zi zm zo zyy:ℤ):0<=(((-1)*(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))+(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy)))\/0<=(((-1)*ze)+(((-1)*zo)+(((-2)*zyy)+(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy)))))\/False:=by omega
theorem d301 (za ze zi zm zo zyy:ℤ):0<=(ze+(zo+(2*zyy+((-1)*(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))))\/False:=by omega
theorem d302 (za ze zi zm zo zyy:ℤ):0<=((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))+((-1)*(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))\/False:=by omega
theorem d303 (za ze zi zm:ℤ):0<=((-1)*(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))\/0<=((-1)+(za+((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))+((-1)*(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))))))\/False:=by omega
theorem d304 (za ze zi zm:ℤ):0<=(1+(((-1)*za)+(((-1)*(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))+(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))))\/False:=by omega
theorem d305 (za ze zi zm:ℤ):0<=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))\/False:=by omega
theorem d306 (za ze zi zm:ℤ):0<=(((-1)*(((za+(3*(ze-zi)))+1)/2))+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))\/0<=(((-2)*ze)+(zi+(((-1)*((zm+1)/2))+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))))\/False:=by omega
theorem d307 (za ze zi zm:ℤ):0<=((((za+(3*(ze-zi)))+1)/2)+((-1)*(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))\/False:=by omega
theorem d308 (za ze zi:ℤ):0<=(((-3)*ze)+(3*zi+(((-1)*za)+(2*(((za+(3*(ze-zi)))+1)/2)))))\/False:=by omega
theorem d309 (za ze zi:ℤ):0<=(1+(3*ze+(((-3)*zi)+(za+((-2)*(((za+(3*(ze-zi)))+1)/2))))))\/False:=by omega
theorem d310 (zd zi zzd:ℤ) (h:((zd+2*zzd)>=(-zi))):0<=(zi+(2*zzd+zd))\/False:=by omega
theorem d311 (zP zR zd zg zg1 zl zo zoPhi2 zyy zzd:ℤ) (h:qkf zl zo zg1 zzd zg zyy zR zP zd zoPhi2):0<=(zo+(2*zg+(zl+(((-2)*zg1)+2*zoPhi2))))\/0<=(2*zg+(zd+(((-2)*zR)+(((-1)*zP)+2*zoPhi2))))\/False:=by unfold qkf at h;omega
theorem d312 (zP zR zd zg zg1 zl zo zoPhi2 zyy zzd:ℤ) (h:qkf zl zo zg1 zzd zg zyy zR zP zd zoPhi2):0<=(zo+(zl+(((-1)*zd)+(((-2)*zg1)+(2*zR+zP)))))\/0<=(((-2)*zg)+(((-1)*zd)+(2*zR+(zP+((-2)*zoPhi2)))))\/False:=by unfold qkf at h;omega
theorem d313 (zP zR zd zg zg1 zl zo zoPhi2 zyy zzd:ℤ) (h:qkf zl zo zg1 zzd zg zyy zR zP zd zoPhi2):0<=(((-1)*zo)+(((-1)*zl)+(zd+(2*zg1+(((-2)*zR)+((-1)*zP))))))\/0<=(((-1)*zo)+(((-2)*zg)+(((-1)*zl)+(2*zg1+((-2)*zoPhi2)))))\/False:=by unfold qkf at h;omega
theorem d314 (zP zT zd zl zo zoPhi2 zyy zzd:ℤ) (h:xhZ zl zo zzd zyy zT zP zd zoPhi2):0<=(zo+(zl+(((-2)*zzd)+(2*zyy+2*zoPhi2))))\/0<=(zd+(((-2)*zT)+(2*zyy+(((-1)*zP)+2*zoPhi2))))\/False:=by unfold xhZ at h;omega
theorem d315 (zP zT zd zl zo zoPhi2 zyy zzd:ℤ) (h:xhZ zl zo zzd zyy zT zP zd zoPhi2):0<=(zo+(zl+(((-2)*zzd)+(((-1)*zd)+(2*zT+zP)))))\/0<=(((-1)*zd)+(2*zT+(((-2)*zyy)+(zP+((-2)*zoPhi2)))))\/False:=by unfold xhZ at h;omega
theorem d316 (zP zT zd zl zo zoPhi2 zyy zzd:ℤ) (h:xhZ zl zo zzd zyy zT zP zd zoPhi2):0<=(((-1)*zo)+(((-1)*zl)+(2*zzd+(zd+(((-2)*zT)+((-1)*zP))))))\/0<=(((-1)*zo)+(((-1)*zl)+(2*zzd+(((-2)*zyy)+((-2)*zoPhi2)))))\/False:=by unfold xhZ at h;omega
theorem d317 (zR zT zg1 zoPhi2 zzd:ℤ) (h:qn3 zzd zR zg1 zT zoPhi2):0<=(((-1)*zzd)+(((-1)*zR)+zoPhi2))\/0<=(((-1)*zg1)+(((-1)*zT)+zoPhi2))\/False:=by unfold qn3 at h;omega
theorem d318 (zR zT zg1 zoPhi2 zzd:ℤ) (h:qn3 zzd zR zg1 zT zoPhi2):0<=(((-1)*zzd)+(zg1+(((-1)*zR)+zT)))\/0<=(zg1+(zT+((-1)*zoPhi2)))\/False:=by unfold qn3 at h;omega
theorem d319 (zR zT zg1 zoPhi2 zzd:ℤ) (h:qn3 zzd zR zg1 zT zoPhi2):0<=(zzd+(((-1)*zg1)+(zR+((-1)*zT))))\/0<=(zzd+(zR+((-1)*zoPhi2)))\/False:=by unfold qn3 at h;omega
theorem d320 (zoPhi2 zs:ℤ) (h:(zs=(max 0 (-zoPhi2)))):0<=(((-1)*zs)+(max 0 (-zoPhi2)))\/False:=by omega
theorem d321 (zoPhi2 zs:ℤ) (h:(zs=(max 0 (-zoPhi2)))):0<=(zs+((-1)*(max 0 (-zoPhi2))))\/False:=by omega
theorem d322 (zoPhi2:ℤ):0<=((-1)*(max 0 (-zoPhi2)))\/0<=(((-1)*zoPhi2)+((-1)*(max 0 (-zoPhi2))))\/False:=by omega
theorem d323 (zoPhi2:ℤ):0<=(zoPhi2+(max 0 (-zoPhi2)))\/False:=by omega
theorem d324 (zoPhi2:ℤ):0<=(max 0 (-zoPhi2))\/False:=by omega
theorem d325 (zP za zd zh zo zyy zzd:ℤ) (h:xwT za zh zo zyy zd zzd zP):0<=(((-1)*za)+(((-1)*zh)+(3*zo+(((-4)*zzd)+(((-2)*zd)+4*zyy)))))\/0<=(zo+(4*zyy+((-2)*zP)))\/False:=by unfold xwT at h;omega
theorem d326 (zd ze zg1 zo zzd:ℤ) (h:zYa ze zo zd zzd zg1):0<=(((-1)*ze)+(((-4)*zzd)+4*zg1))\/0<=(((-1)*zo)+(2*zd+4*zg1))\/False:=by unfold zYa at h;omega
theorem d327 (zd ze zg1 zo zzd:ℤ) (h:zYa ze zo zd zzd zg1):0<=(((-1)*ze)+(zo+(((-4)*zzd)+((-2)*zd))))\/0<=(zo+(((-2)*zd)+((-4)*zg1)))\/False:=by unfold zYa at h;omega
theorem d328 (zd ze zg1 zo zzd:ℤ) (h:zYa ze zo zd zzd zg1):0<=(ze+(((-1)*zo)+(4*zzd+2*zd)))\/0<=(ze+(4*zzd+((-4)*zg1)))\/False:=by unfold zYa at h;omega
theorem d329 (za ze zg zh zo zyy:ℤ) (h:zEH ze za zh zo zyy zg):0<=(((-1)*ze)+(za+(zh+(((-2)*zo)+((-4)*zyy)))))\/0<=(za+(zh+(((-2)*zo)+((-4)*zg))))\/False:=by unfold zEH at h;omega
theorem d330 (za ze zg zh zo zyy:ℤ) (h:zEH ze za zh zo zyy zg):0<=(ze+(((-1)*za)+(((-1)*zh)+(2*zo+4*zyy))))\/0<=(ze+(((-4)*zg)+4*zyy))\/False:=by unfold zEH at h;omega
theorem d331 (zg1:ℤ) (h:((zg1%4)=0)):0<=(((-1)*zg1)+(4*(zg1/4)))\/False:=by omega
theorem d332 (zg1:ℤ):0<=(zg1+((-4)*(zg1/4)))\/False:=by omega
theorem d333 (zR zT:ℤ) (h:(((zR-zT)%16)=0)):0<=(((-1)*zR)+(zT+(16*((zR-zT)/16))))\/False:=by omega
theorem d334 (zR zT:ℤ):0<=(zR+(((-1)*zT)+((-16)*((zR-zT)/16))))\/False:=by omega
theorem d335 (zm zth:ℤ):0<=(((-1)*((zm+1)/2))+(min ((zm+1)/2) (zth-zm)))\/0<=(((-1)*zth)+(zm+(min ((zm+1)/2) (zth-zm))))\/False:=by omega
theorem d336 (zm zth:ℤ):0<=(zth+(((-1)*zm)+((-1)*(min ((zm+1)/2) (zth-zm)))))\/False:=by omega
theorem d337 (zH zb ze zi:ℤ) (h:uev ze zi zb zH):0<=((-1)*ze)\/0<=((-1)*zb)\/((-1)*zi)<0\/False:=by unfold uev at h;omega
theorem d340 (zh zi zm zth:ℤ):0<=(zi+(zh+(((-1)*zth)+(((zm+1)/2)+(max 0 (((zth-((zm+1)/2))-zh)-zi))))))\/False:=by omega
theorem d341 (zh zi zm zth:ℤ):0<=(max 0 (((zth-((zm+1)/2))-zh)-zi))\/False:=by omega
theorem d342 (zP za zd zi zl zsec:ℤ) (h:(((((((0+((-1)*zl))+1*za)+2*zd)+((-1)*(za%2)))+3*zi)+2*zP)+3*zsec)<0):0<=((-1)+(((-3)*zi)+(zl+(((-2)*zd)+(((-2)*zP)+(((-3)*zsec)+((-2)*(za/2))))))))\/False:=by omega
theorem d343 (zg1 zsec:ℤ) (h:((zg1-(zg1%2))<=zsec)):0<=(((-2)*(zg1/2))+zsec)\/False:=by omega
theorem d344 (zg1:ℤ):0<=(1+(((-1)*zg1)+(2*(zg1/2))))\/False:=by omega
theorem d347 (zg1:ℤ) (h:((zg1%8)=0)):0<=(((-1)*zg1)+(8*(zg1/8)))\/False:=by omega
theorem d348 (zg1:ℤ):0<=(zg1+((-8)*(zg1/8)))\/False:=by omega
theorem d349 (zPay zR zT:ℤ) (h:(((zR-zT)-((zR-zT)%16))<=zPay)):0<=(((-16)*((zR-zT)/16))+zPay)\/False:=by omega
theorem d350 (zR zT:ℤ):0<=(15+(((-1)*zR)+(zT+(16*((zR-zT)/16)))))\/False:=by omega
theorem d351 (zP zR zg zh zi zm zth:ℤ) (h:qlA zg zi zR zth zm zh zP):0<=(zi+(((-1)*zg)+(zR+(zP+(((max 0 (((zth-((zm+1)/2))-zh)-zi))+1)/2)))))\/False:=by unfold qlA at h;omega
theorem d352 (za ze zh zi zm zo:ℤ) (h:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/(2*zm<=zh)))):(1+((-1)*ze))<0\/0<=((-1)*ze)\/((-1)*zi)<0\/zi<0\/0<=((-1)+(zo+((-2)*(zo/2))))\/(zo+((-2)*(zo/2)))<0\/0<=(za+((-1)*zm))\/0<=(zh+((-2)*zm))\/False:=by omega
theorem d353 (zH zR zi zk zl zs zw:ℤ) (h:(((((((0+2*zk)+((-1)*zl))+((-1)*zs))+6*zi)+((-1)*zR))+1*zH)+1*zw)<0):0<=((-1)+(((-6)*zi)+(((-1)*zH)+(((-2)*zk)+(zl+(zR+(zs+((-1)*zw))))))))\/False:=by omega
theorem d356 (za ze zi zm:ℤ):0<=(2*ze+(((-1)*zi)+(((zm+1)/2)+((-1)*(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))))\/False:=by omega
theorem d357 (zP za zd zh zo zyy zzd:ℤ) (h:xwT za zh zo zyy zd zzd zP):0<=(((-1)*za)+(((-1)*zh)+(2*zo+(((-4)*zzd)+(((-2)*zd)+2*zP)))))\/0<=(((-1)*zo)+(((-4)*zyy)+2*zP))\/False:=by unfold xwT at h;omega
theorem d358 (za ze zg zh zo zyy:ℤ) (h:zEH ze za zh zo zyy zg):0<=(((-1)*ze)+(4*zg+((-4)*zyy)))\/0<=(((-1)*za)+(((-1)*zh)+(2*zo+4*zg)))\/False:=by unfold zEH at h;omega
theorem d359 (zH zP zR za zd zi zk zl zo zs zw:ℤ) (h:((((((((((((16*zk-(5*zl))-(18*zs))+5*za)+6*zd)+1*zo)-(5*(za%2)))+55*zi)+8*zP)-(6*zR))+11*zH)+6*zw)>=0)):0<=(55*zi+(11*zH+(zo+(16*zk+(((-5)*zl)+(6*zd+(((-6)*zR)+(((-18)*zs)+(8*zP+((10*(za/2))+6*zw))))))))))\/False:=by omega
theorem d367 (za zd ze zg1 zi zm zo zyy zzd:ℤ) (h:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+2*zyy)+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))):0<=((-1)*zm)\/0<=(ze+(((-1)*zi)+(((-1)*zm)+(za+(2*zd+(4*zg1+(2*zyy+((-1)*(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+2*zyy))))))))))\/False:=by omega
theorem d383 (zR zZz za zg zo zyy:ℤ) (h:zuJ zZz zo zg zyy za zR):0<=(((-1)*za)+(zo+(zg+(((-1)*zR)+(((-1)*zZz)+zyy)))))\/False:=by unfold zuJ at h;omega
theorem d414 (zU:ℤ) (h:((zU%2)=0)):0<=(((-1)*zU)+(2*(zU/2)))\/False:=by omega
theorem d416 (zU:ℤ):0<=(zU+((-2)*(zU/2)))\/False:=by omega
end Native
end ProximityPrize.SubmissionBinaryLower.Projection68Core
end
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsCompanionGather63
section UnitCompanionCharge68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufQ (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w fee Pay:ℤ):ℤ:=match c with
 | .four =>if flag then 10*k-7*s+7*a+4*d-2*o-15*z+46*i-27*b+7*R+34*H+2*v else 0
 | .eight =>8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H
 | .ha =>0
 | .hb =>2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v
 | .eb =>0
 | .pb =>11*k+3*a+2*d+1*o-2*z+51*i-15*b+2*H-1*T+8*v
 | .qa =>0
 | .qb =>0
 | .lg =>0
 | .nq =>if flat then (if pure then 38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w else 7*k-4*l-6*s+2*a-1*d+4*o-2*z+33*i-9*b+7*P-6*R+9*H+2*T+7*w+1*Pay) else 4*k-1*l+2*a+2*o-2*z+22*i-6*b+4*P-1*R+8*H+6*T+1*w+3*Pay
 | .nr =>if flat then 21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v else 0
 | _ =>0
theorem uArX {c:Tag} {flag active flat pure:Bool} {Pay:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
 (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
 (common:c.zero=false->d+2*min g g₁<=P) (root:u2s c flat R T Pay/\(c=.nq->u0s flat pure R T Pay))
 (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=ufQ c flag flat pure k l s a d o (a%2) i b yy P R H T v w fee Pay:=by
 have pole0:e=1->i=0->a=1->h=0->m<=1:=by
  intro en iz an hn
  by_contra! hm
  exact (not_le.mpr hm) (local66 en iz an 0 (by clear*-hn;omega) (by omega))
 cases c with
 | nq =>
  have site68:=root.2 rfl
  cases flat
  ·exact uDBe r p exc exc0 exc1 Pay site68 (common rfl) pole0
  simp only [u0s,ite_true] at site68
  cases pure
  ·exact uDBd r p exc exc0 exc1 Pay site68.1 site68.2 (common rfl) local66 pole0
  ·exact uBCm r p exc exc0 exc1 site68.2 (common rfl) local66 pole0
 | eb =>exact le_refl (0:ℤ)
 | pb =>exact r68pb r p
 | lg =>exact le_refl (0:ℤ)
 | hb =>exact r68hb r p
 | qb =>exact le_refl (0:ℤ)
 | eight =>exact uAkr r p det0
 | four =>
  cases flag
  ·exact le_refl (0:ℤ)
  ·exact uDBf r p det0
 | ha =>exact le_refl (0:ℤ)
 | qa =>exact le_refl (0:ℤ)
 | nr =>
  cases flat
  ·exact le_refl (0:ℤ)
  ·exact u5H r p (root.1 rfl) (common rfl) local66
 | _ =>exact le_refl (0:ℤ)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionCharge68
section UnitCompanionGather63
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxHeartbeats 1200000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
theorem uDBb (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 {flag active:Bool} (det0:ulN .eight flag active (k+4*H) o l a g yy R T v w fee):
 0<=k+2*d+3*i+T:=by
 have tp:=r.tp
 by_cases pos:0<=d
 ·omega
 have vals:d=-1/\o=-1/\i=1/\e=1/\a=0/\y=1:=by
  have se:=r.data.site
  have an:=r.data.leading
  have hn:=r.data.middle
  have eq:=r.data.factor
  have so:=r.data.source
  have ss:=r.data.second_source
  have fo:=r.data.second_factor
  omega
 have gp:0<g:=by
  have gy:=(r.node vals.2.2.2.1).1
  split at gy <;>omega
 have yr:yy=0:=r.red.resolve_left (ne_of_gt gp)
 obtain ⟨xr,_,_,zr,eq,_,_,ez,_,_,pick⟩:=r.raw.atPlace
 have pt:=pick.old rfl
 simp only [Tag.route,Route.point] at pt
 obtain ⟨_,_,_,z₀,_,_,_,ez₀,info⟩:=det0
 simp only [unC] at info
 have cong:z₀%4=0:=info.2.1
 have k4:k%4=0:=by omega
 have t4:T%4=3:=by omega
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
def ufP (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee:ℤ):ℤ:=match c with
 | .ea =>2*k-l-d+o+6*i-R+2*H+v+2*w
 | .eight =>4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H
 | .four =>if flag then 3*k-l+9*i-R+v+4*fee else 2*k-s+a+d+6*i+v
 | .ha =>if flag then 2*k-2*l+a-z+10*i-b+4*fee else k-l+a+2*d-o-z+4*i+4*yy+2*v
 | .hb =>2*k-l-s+a-3*z+9*i+2*yy+H+v
 | .nq =>5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w
 | .pb =>k+a-d+2*o-z+4*i-2*T+2*v
 | .qa =>k-d+o+2*z+3*i-2*b+T
 | .qb =>2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v
 | .tilt =>3*k-2*l+4*a+12*d-6*o-6*z+12*i
 | _ =>0
theorem uArS {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee):
 0<=ufP c flag k l s a d o (a%2) i b yy P R H T v w fee:=by
 cases c with
 | ea =>exact r63ea r p
 | eight =>exact FPu r p
 | four =>
  cases flag
  ·exact uDBP r p det0
  ·exact uDBO r p det0
 | ha =>
  cases flag
  ·exact Vkf r p det0
  ·exact Vqe r p det0
 | hb =>exact r63hb r p
 | nq =>exact jdb r p
 | pb =>exact r63pb r p
 | qa =>exact r63qa r p
 | qb =>exact r63qb r p
 | tilt =>exact uDBQ r p
 | _ =>exact le_refl (0:ℤ)
variable {exc:ℤ}
theorem r64ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=k-2*d+o+a%2+2*i+T:=by
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,_,_,_,pick⟩:=r.raw.atPlace
 have ht:=r.tp
 have site:=r.data.site
 have fac:=r.data.second_factor
 have src:=r.data.second_source
 have ke:=r.ke
 have even:u₀%2=0:=(show Half (g-yy) (R-T) x₀ y₀ u₀ z₀ from pick.new).e
 omega
def ufT (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight =>if active then
  (if flag then 2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*fee
   else 2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*w)
  else 7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H
 | .pb =>k+a+3*i-2*T+2*v+2*o-4*d
 | .ea =>2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w
 | .eb =>1*k+1*a+1*d+1*z+1*i+1*v
 | .hb =>2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v
 | .nr =>17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v
 | .nq =>8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc
 | .qa =>2*k+1*a+3*z+6*i-4*b+2*T
 | .ns =>k-2*d+o+z+2*i+T
 | .ha =>if flag then 0 else 2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v
 | .four =>if flag then 2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R else 3*k+2*a-4*z+12*i+2*v
 | _ =>0
theorem uArT {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
 (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=ufT c flag active k l s a d o (a%2) i b yy P R H T v w fee exc:=by
 cases c with
 | eight =>
  cases active
  ·exact uBCf r p det0
  cases flag
  ·exact uBCe r p det0
  ·exact uDBR r p det0
 | pb =>exact xI8 r p
 | ea =>exact r64ea r p
 | eb =>exact r64eb r p
 | hb =>exact r64hb r p
 | nr =>exact jqc r p
 | nq =>exact FMO r p exc exc0 exc1
 | qa =>exact r64qa r p
 | ns =>exact r64ns r
 | ha =>
  cases flag
  ·exact Vqm r p det0
  ·exact le_refl (0:ℤ)
 | four =>
  cases flag
  ·exact uDBT r p det0
  ·exact uDBS r p det0
 | _ =>exact le_refl (0:ℤ)
def ufK (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .hb =>2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v
 | .qb =>1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v
 | .tilt =>2*k-2*l+1*a-1*z+10*i-2*b+2*w
 | .ea =>2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w
 | .eb =>1*k-1*s+1*d+2*z+1*i
 | .qa =>2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v
 | .nr =>74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v
 | .ns =>2*k-1*l-2*s+1*o+8*i+2*P
 | .ha =>if flag then 0 else 3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v
 | .nq =>7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w
 | .four =>if flag then 4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v else 1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H
 | .eight =>4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H
 | _ =>0
theorem uz8 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
 (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=ufK c flag active k l s a d o (a%2) i b yy P R H T v w fee exc:=by
 cases c with
 | hb =>exact r65hb r p
 | qb =>exact r65qb r p
 | tilt =>exact uDBW r p
 | ea =>exact r65ea r p
 | eb =>exact r65eb r p
 | qa =>exact r65qa r p
 | nr =>exact zPe r p
 | ns =>exact xfm r p
 | ha =>
  cases flag
  ·exact Fvx r p det0
  ·exact le_refl (0:ℤ)
 | nq =>exact xXO r p exc exc0 exc1
 | four =>
  cases flag
  ·exact uDBV r p det0
  ·exact uDBU r p det0
 | eight =>exact uBCg r p det0
 | _ =>exact le_refl (0:ℤ)
def ufb (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .four =>if flag then 1*k-1*s+1*a-2*z+5*i-4*b+1*R+1*H else 3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v
 | .ha =>if flag then 0 else 1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v
 | .ea =>3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v
 | .eb =>1*k+1*d+2*z+3*i-2*b+1*v
 | .pb =>3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v
 | .nr =>161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v
 | .nq =>16*k-6*l-16*s+4*a+6*d+1*o-4*z+57*i-1*b+8*P-4*R+1*H+4*w+1*exc
 | .eight =>7*k-2*l-5*s+2*a+3*d-2*o-2*z+24*i-8*b+1*R+2*H
 | _ =>0
theorem uASW {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
 (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
 (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=ufb c flag active k l s a d o (a%2) i b yy P R H T v w fee exc:=by
 have pole0:e=1->i=0->a=1->h=0->m<=1:=by
  intro en iz an hn
  by_contra! hm
  exact (not_le.mpr hm) (local66 en iz an 0 (by clear*-hn;omega) (by omega))
 have pole4:e=1->i=0->a=1->h=4->m<=2:=by
  intro en iz an hn
  by_contra! hm
  have le:=local66 en iz an 1 (by clear*-hn;omega) (by omega)
  clear*-le hm;omega
 cases c with
 | four =>
  cases flag
  ·exact uDBY r p det0
  ·exact uDBX r p det0
 | ha =>
  cases flag
  ·exact xWf r p det0
  ·exact le_refl (0:ℤ)
 | ea =>exact r66ea r p
 | eb =>exact r66eb r p
 | pb =>exact r66pb r p
 | nr =>exact Fu8 r p pole4
 | nq =>exact r66nq r p pole0 exc exc0 exc1
 | eight =>exact uBCj r p
 | _ =>exact le_refl (0:ℤ)
def ufp (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight =>7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H
 | .ha =>if flag then 0 else 3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v
 | .pb =>1*k+2*o+4*i-2*T+2*v
 | _ =>0
theorem uArU {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
 (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
 (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=ufp c flag active k l s a d o (a%2) i b yy P R H T v w fee exc:=by
 cases c with
 | ha =>
  cases flag
  ·exact uBCi r p det0
  ·exact le_refl (0:ℤ)
 | pb =>exact Fgq r p
 | eight =>exact uBCh r p
 | _ =>exact le_refl (0:ℤ)
def ufh (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight =>1*k+2*d+3*i+1*T
 | .ha =>if flag then 0 else 3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w
 | .pb =>10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v
 | _ =>0
theorem uArW {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v)
 (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
 (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
 (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=ufh c flag active k l s a d o (a%2) i b yy P R H T v w fee exc:=by
 cases c with
 | ha =>
  cases flag
  ·exact uDBc r p det0
  ·exact le_refl (0:ℤ)
 | pb =>exact FK3 r p
 | eight =>simpa only [ufh,one_mul] using uDBb r det0
 | _ =>exact le_refl (0:ℤ)
end
section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
def ufS (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .tilt =>k-l+2*a+2*d-4*z+7*i+w
 | .eb =>2*k-s+a-d+o+6*i+2*v
 | .four =>3*k-2*s+a+d+z+8*i+v
 | .eight =>10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H
 | .ha =>12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w
 | .hb =>2*k-l-s+a-2*z+8*i-2*b+2*yy+v
 | .qa =>2*k+d+z+7*i-2*b+2*T
 | .nq =>12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w
 | .nr =>83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v
 | _ =>grade c k l s a d o z i b yy P R H T v w
theorem Xk7 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v):
 0<=ufS c k l s a d o (a%2) i b yy P R H T v w:=by
 cases c with
 | tilt =>exact VlE r p
 | eb =>exact qDe r p
 | four =>exact zyp r p
 | eight =>exact zDN r p
 | ha =>exact xON r p
 | hb =>exact qWT r p
 | qa =>exact qDx r p
 | nq =>exact wwi r p
 | nr =>exact zw0 r p
 | _ =>exact charge r p
end
inductive qRU where
 | c75gN
 | c75gS
 | c75gW
 | c75f8
 | c75gA
 | c75gB
 | c75gC
 | c75gE
 | c75gG
 | c75gJ
 | b76gL
 | c75gO
 | c75gP
 | c75gQ
 | fourth2_0
 | eighth520Parity
 | eighth521_0
 | root410_0
 | extra76f4
 | extra76f8
 | extra76f9
 | extra76gC
 | extra76gD
 | extra76gN
 | extra76gZ
 | even1_0
 | product0_0
 | product3_0
 | logarithm0_0
 | nq2_low_s2_0
 | nq2_tpl_s2_0
 | nq2_tpl_g4_0
 | nq3_s2_1
 | nq3_g4_1
 | nq4_1
 | nq4_2
 | nq5_s2_1
 | nq5_s2_3
 | nq5_s4_1
 | nq5_s4_2
 | nq5_g8_1
 | b76gF
 | nq5_g8_2
 | nq6_s1_0
 | nq6_g2_1
 | nr3_1
 | nr6_s2_0
 | nr6_g4_0
def utO (t:wdb):Prop:=match t with
 | .two =>False
 | _ =>True
def uzm (t:wdb):Prop:=match t with
 | .two | .four =>False
 | _ =>True
inductive wep:qRU-> Tag-> Bool-> Bool-> Bool-> Bool-> Bool-> Bool-> Bool-> Bool-> wdb-> Prop where
 | c75gN {flag active:Bool}:wep .c75gN .nr flag active true true true true true false .eight
 | c75gS {flag active deeper top:Bool}:wep .c75gS .nr flag active true true false true deeper top .two
 | c75gW {active flat pure fine even deeper top:Bool} {tier:wdb}:wep .c75gW .pa false active flat pure fine even deeper top tier
 | c75f8 {flag active:Bool} {tier:wdb} (lv:utO tier):wep .c75f8 .nq flag active true true true true true false tier
 | c75gA {flag active:Bool} {tier:wdb} (lv:utO tier):wep .c75gA .nq flag active true true true true true true tier
 | c75gB {flag active:Bool}:wep .c75gB .nq flag active true true true true true true .two
 | c75gC {flag active top:Bool} {tier:wdb} (lv:utO tier):wep .c75gC .nq flag active true true true true false top tier
 | c75gE {flag active deeper top:Bool} {tier:wdb}:wep .c75gE .nq flag active true true false false deeper top tier
 | c75gG {flag active deeper top:Bool}:wep .c75gG .nq flag active true true false true deeper top .two
 | c75gJ {flag active fine deeper top:Bool} {tier:wdb}:wep .c75gJ .nq flag active true false fine false deeper top tier
 | b76gL {flag active top:Bool} {tier:wdb}:wep .b76gL .nr flag active true true true true false top tier
 | c75gO {flag active:Bool}:wep .c75gO .nr flag active true true true true true false .full
 | c75gP {flag active:Bool} {tier:wdb}:wep .c75gP .nr flag active true true true true true true tier
 | c75gQ {flag active deeper top:Bool} {tier:wdb} (lv:utO tier):wep .c75gQ .nr flag active true true false true deeper top tier
 | fourth2_0 {active flat pure fine even deeper top:Bool} {tier:wdb}:wep .fourth2_0 .four false active flat pure fine even deeper top tier
 | eighth520Parity {flag flat pure fine even deeper top:Bool} {tier:wdb}:wep .eighth520Parity .eight flag false flat pure fine even deeper top tier
 | eighth521_0 {flat pure fine even deeper top:Bool} {tier:wdb}:wep .eighth521_0 .eight false true flat pure fine even deeper top tier
 | root410_0 {active flat pure fine even deeper top:Bool} {tier:wdb}:wep .root410_0 .ha true active flat pure fine even deeper top tier
 | extra76f4 {flag active flat pure fine even deeper top:Bool} {tier:wdb}:wep .extra76f4 .lg flag active flat pure fine even deeper top tier
 | extra76f8 {flag active:Bool} {tier:wdb} (lv:utO tier):wep .extra76f8 .nq flag active true true true true true false tier
 | extra76f9 {flag active:Bool}:wep .extra76f9 .nq flag active true true true true true false .two
 | extra76gA {flag active:Bool} {tier:wdb} (lv:utO tier):wep .extra76f8 .nq flag active true true true true true true tier
 | extra76gC {flag active top:Bool} {tier:wdb} (lv:utO tier):wep .extra76gC .nq flag active true true true true false top tier
 | extra76gD {flag active top:Bool}:wep .extra76gD .nq flag active true true true true false top .two
 | extra76gN {flag active:Bool}:wep .extra76gN .nr flag active true true true true true false .eight
 | extra76gZ {flag active flat pure fine even deeper top:Bool} {tier:wdb}:wep .extra76gZ .pb flag active flat pure fine even deeper top tier
 | even1_0 {flag active flat pure fine even deeper top:Bool} {tier:wdb}:wep .even1_0 .eb flag active flat pure fine even deeper top tier
 | logarithm0_0 {flag active flat pure fine even deeper top:Bool} {tier:wdb}:wep .logarithm0_0 .lg flag active flat pure fine even deeper top tier
 | nq2_tpl_g4_0 {flag active:Bool} {tier:wdb} (lv:utO tier):wep .nq2_tpl_g4_0 .nq flag active true true true true true true tier
 | nq3_s2_1 {flag active top:Bool}:wep .nq3_s2_1 .nq flag active true true true true false top .two
 | nq4_1 {flag active deeper top:Bool} {tier:wdb}:wep .nq4_1 .nq flag active true true false false deeper top tier
 | nq4_2 {flag active deeper top:Bool} {tier:wdb}:wep .nq4_2 .nq flag active true true false false deeper top tier
 | nq5_s2_1 {flag active deeper top:Bool}:wep .nq5_s2_1 .nq flag active true true false true deeper top .two
 | nq5_s2_3 {flag active deeper top:Bool}:wep .nq5_s2_3 .nq flag active true true false true deeper top .two
 | nq5_s4_1 {flag active deeper top:Bool}:wep .nq5_s4_1 .nq flag active true true false true deeper top .four
 | b76gH {flag active deeper top:Bool}:wep .b76gF .nq flag active true true false true deeper top .four
 | nq5_s4_2 {flag active deeper top:Bool}:wep .nq5_s4_2 .nq flag active true true false true deeper top .four
 | nq5_g8_1 {flag active deeper top:Bool} {tier:wdb} (lv:uzm tier):wep .nq5_g8_1 .nq flag active true true false true deeper top tier
 | b76gF {flag active deeper top:Bool} {tier:wdb} (lv:uzm tier):wep .b76gF .nq flag active true true false true deeper top tier
 | nq5_g8_2 {flag active deeper top:Bool} {tier:wdb} (lv:uzm tier):wep .nq5_g8_2 .nq flag active true true false true deeper top tier
 | nq6_s1_0 {flag active fine deeper top:Bool} {tier:wdb}:wep .nq6_s1_0 .nq flag active true false fine false deeper top tier
 | nq6_g2_1 {flag active fine deeper top:Bool} {tier:wdb}:wep .nq6_g2_1 .nq flag active true false fine true deeper top tier
 | nr3_1 {flag active:Bool}:wep .nr3_1 .nr flag active true true true true true false .eight
 | nr6_g4_0 {flag active deeper top:Bool} {tier:wdb} (lv:utO tier):wep .nr6_g4_0 .nr flag active true true false true deeper top tier
def ufq (c:qRU) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .c75gN => 2*k+(-1)*l+(-5)*s+1*a+9*d+(-1)*z+13*i+(-1)*b+6*yy+3*P+(-2)*R+1*H+3*v+5*sec
 | .c75gS => 1*k+(-2)*s+1*a+2*d+(-1)*z+4*i+2*yy+1*v+2*sec
 | .c75gW => 2*k+(-1)*s+1*a+(-1)*z+7*i+1*v
 | .c75f8 => 5*k+(-1)*l+(-6)*s+1*a+4*d+(-1)*o+(-1)*z+18*i+2*P
 | .c75gA => 38*k+(-75)*s+19*a+38*d+(-19)*z+152*i+(-21)*b+38*P+1*R
 | .c75gB => (-21)*s+9*a+28*d+(-9)*z+23*i+(-1)*b+24*P+1*R+19*sec
 | .c75gC => 4*k+(-1)*l+(-5)*s+1*a+2*d+(-1)*z+14*i+2*P+(-1)*R+1*w
 | .c75gE => 1*k+(-2)*s+1*a+1*d+(-1)*z+4*i+1*P
 | .c75gG => 5*k+(-1)*l+(-4)*s+1*a+2*d+1*o+(-1)*z+19*i+4*P+(-2)*R+2*H+3*T+2*w
 | .c75gJ => (-1)*l+1*a+2*d+(-1)*z+5*i+2*P+2*sec
 | .b76gL => 8*P+3*Pay-2*R+6*T+12*a-34*b+24*d+132*i+30*k+4*o-44*s+12*v+24*yy-12*z
 | .c75gO => 52*k+(-70)*s+25*a+35*d+8*o+(-25)*z+206*i+(-25)*b+2*yy+49*P+32*T+1*v+16*Pay
 | .c75gP => 35*k+(-67)*s+17*a+34*d+(-1)*o+(-17)*z+138*i+(-21)*b+32*P+1*R+1*H
 | .c75gQ => 2*k+(-2)*s+1*a+1*o+(-1)*z+11*i+2*P+2*T+1*Pay
 | .fourth2_0 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*v
 | .eighth520Parity => 16*k-2*l-16*s+6*a+4*d-2*o-10*z+60*i-32*b+4*R+8*H
 | .eighth521_0 => 0+1*k+(-1)*l+(-2)*d+2*o+(-1)*z+4*i+(-2)*b+4*yy+(-1)*R+2*w
 | .root410_0 => 0+1*k+(-1)*l+1*a+2*d+(-1)*o+(-1)*z+5*i+(-1)*b+2*yy+1*v+1*fee
 | .extra76f4 => 1*k-1*l+5*i-1*b+1*v
 | .extra76f8 => 3*k-1*l-2*s+1*d+1*o+12*i+3*P-2*R+2*H+2*T+2*w
 | .extra76f9 => 1*k-4*l+2*a+11*d-2*o-2*z+12*i+6*P-1*R+3*T+2*w+24*sec
 | .extra76gC => -2*s+1*a+3*d-1*z+4*i+3*P+2*H+2*exc
 | .extra76gD => 2*k-2*l+6*i-2*R+2*w+3*sec
 | .extra76gN => 1*k-2*s+1*a-1*d+1*o-1*z+4*i+1*P
 | .extra76gZ => 1*k-1*d+2*o+4*i+1*yy-2*T+2*v
 | .even1_0 => 0+2*k+(-1)*s+1*a+6*i+2*v
 | .product0_0 => 0+1*k+(-1)*s+1*a+(-2)*z+4*i
 | .product3_0 => 0+1*k+(-1)*d+2*o+1*z+4*i+(-1)*b+1*yy+(-2)*T+2*v
 | .logarithm0_0 => 0+1*k+(-1)*l+(-2)*d+1*o+(-1)*z+5*i+1*v
 | .nq2_low_s2_0 => 0+(-1)*l+1*a+(-1)*d+1*o+(-1)*z+2*i+1*P+5*sec
 | .nq2_tpl_s2_0 => 0+2*a+2*d+(-2)*z+2*i+1*R+1*T+6*sec
 | .nq2_tpl_g4_0 => 0+15*k+(-5)*l+(-21)*s+7*a+7*d+3*o+(-7)*z+53*i+13*P+(-8)*R+6*H+8*w
 | .nq3_s2_1 => 0+(-1)*l+1*a+2*d+(-1)*z+2*i+2*P+3*sec
 | .nq3_g4_1 => 0+10*k+(-3)*l+(-11)*s+5*a+2*d+1*o+(-5)*z+34*i+(-10)*b+4*P+(-3)*R+1*H+4*w
 | .nq4_1 => 0+(-1)*l+1*a+2*d+(-1)*z+3*i+2*P+3*sec
 | .nq4_2 => 0+1*k+(-1)*l+3*i+(-1)*R+1*w+2*sec
 | .nq5_s2_1 => 0+19*k+(-3)*l+(-25)*s+8*a+13*d+1*o+(-8)*z+84*i+(-17)*b+15*P+(-3)*R+4*T+4*w+2*Pay
 | .nq5_s2_3 => 0+2*k+(-1)*l+(-2)*s+1*d+1*o+9*i+3*P+(-2)*R+2*H+1*T+2*w+1*exc
 | .nq5_s4_1 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+9*i+(-2)*b+1*P+2*T+1*Pay
 | .nq5_s4_2 => 0+2*k+(-1)*l+(-1)*s+6*i+(-1)*R+1*H+1*w
 | .nq5_g8_1 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*P+2*T+1*Pay
 | .b76gF => 4*k-l-4*s+a+d-z+14*i-4*b+P+w
 | .nq5_g8_2 => 0+2*k+(-1)*l+(-1)*s+6*i+(-1)*R+1*H+1*w
 | .nq6_s1_0 => 0+(-1)*l+1*a+2*d+(-1)*z+3*i+2*P+3*sec
 | .nq6_g2_1 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*P+2*T+1*Pay
 | .nr3_1 => 0+2*k+(-1)*l+(-3)*s+1*a+3*d+1*o+(-1)*z+8*i+4*yy+1*P+(-1)*R+2*H+2*v+2*exc+2*sec
 | .nr6_s2_0 => 0+1*k+(-2)*s+1*a+1*o+(-1)*z+4*i+2*yy+1*v+1*sec
 | .nr6_g4_0 => 0+2*k+(-1)*s+1*a+(-1)*d+1*o+(-1)*z+8*i+1*P+2*T+1*Pay
def wn8 (even pure fine:Bool) (tier:wdb) (g z cost R T u:ℤ):Prop:=
 if even then match tier with
 | .two =>upC 2 g z cost R T u
 | .four =>pure=true->upC 4 g z cost R T u
 | .eight =>pure=true->fine=true->upC 8 g z cost R T u
 | .full =>True
 else upC 1 g z cost R T u
structure wil (c:Tag) (flag active flat pure fine even deeper top:Bool) (tier:wdb) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):Prop where
 g60:0<=grade c k l s a d o z i b yy P R H T v w
 g61:0<=ue7 c k l s a d o z i b yy P R H T v w
 g62:0<=ufS c k l s a d o z i b yy P R H T v w
 g63:0<=ufP c flag k l s a d o z i b yy P R H T v w fee
 g64:0<=ufT c flag active k l s a d o z i b yy P R H T v w fee exc
 g65:0<=ufK c flag active k l s a d o z i b yy P R H T v w fee exc
 g66:0<=ufb c flag active k l s a d o z i b yy P R H T v w fee exc
 g66b:0<=ufp c flag active k l s a d o z i b yy P R H T v w fee exc
 g67b:0<=ufh c flag active k l s a d o z i b yy P R H T v w fee exc
 g67:0<=ufH c flag flat k l s a d o z i b yy P R H T v w fee Pay
 g68:0<=ufQ c flag flat pure k l s a d o z i b yy P R H T v w fee Pay
 g69:0<=ufi c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec
 g70:0<=ufL c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec
 g71:∀ alt:Bool,0<=ufY c flag active flat pure fine even alt deeper top tier k l s a d o z i b yy P R H T v w fee Pay exc sec
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionGather63
end ProofsCompanionGather63
