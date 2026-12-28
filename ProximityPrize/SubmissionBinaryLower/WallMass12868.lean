import ProximityPrize.SubmissionBinaryLower.NarrowPair74
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.FinalTiny73
import ProximityPrize.SubmissionBinaryLower.TransferF73
import ProximityPrize.SubmissionBinaryLower.FinalJoint73
import ProximityPrize.SubmissionBinaryLower.JointEleven73
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucG.R512x75
open Polynomial ucw
set_option maxHeartbeats 9000000
set_option maxRecDepth 6500
noncomputable section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def utZ:Ix->List BF64:=
 Sum.elim ![[elt 0xb4608c13fa4ba28c,elt 0x876bf19e111075ed,elt 0x97c7df857df0b132,elt 0x1cf336b6d9e25445,elt 0xf4b73e70cfeb36fd],[elt 0xaf82e42129f43a5e,elt 0x4ca1ce7f4c58a4d1,elt 0x21eaf0815a575865,elt 0xc768b82d80dc78ba,elt 0x69533a17eeb2c5b2]] ![[elt 0x1b2ca8ba0a8ec49a,elt 0x586ca0e7fc4b53d9,elt 0x29b76a427f06977c,elt 0x5e01c3e42b44c51d,elt 0x936cdb2006807c9f],[elt 0x4302f1da6a390601,elt 0xe7f4beac52e32122,elt 0x4490d8470422fc3e,elt 0xdaca824862467162,elt 0x8b1e87a98e6b680f],[elt 0x5ba737e599cde48a,elt 0x900323c42fbe70a8,elt 0x54a7ad778adea079,elt 0x28d0aed1eb1939f2,elt 0xd4297cecb48315e1]]
private def uAa5:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b]
private theorem uvY:labels 1 2 low9 high9 (Sum.inl 0)=uAa5:=by
 decide +kernel
private def uAa6:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26,elt 0xafc73effc9e76542]
private theorem uvZ:labels 1 2 low9 high9 (Sum.inl 1)=uAa6:=by
 decide +kernel
private def uAa7:List BF64:=[elt 0xa9d885094f9a8f54,elt 0x3d898147ceffb898,elt 0xce46d3a95372dfb6,elt 0xb8adbb00db82d99,elt 0xd854c95832b611d8,elt 0xc7deffd745a398b9,elt 0x5ffb17f6e9e72aae,elt 0xc15786d36742a8ea,elt 0xc0f4538ce2404be,elt 0x54bbd143c49c34ed,1]
private theorem uva:labels 1 2 low9 high9 (Sum.inr 0)=uAa7:=by
 decide +kernel
private def uAa8:List BF64:=[0,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
private theorem uvb:labels 1 2 low9 high9 (Sum.inr 1)=uAa8:=by
 decide +kernel
private def uAa9:List BF64:=[0,0,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem uvc:labels 1 2 low9 high9 (Sum.inr 2)=uAa9:=by
 decide +kernel
private theorem uDJE: ∀ t:Ix,
  dot 4 (utZ (Sum.inl 0)) (labels 1 2 low9 high9 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJF: ∀ t:Ix,
  dot 4 (utZ (Sum.inl 1)) (labels 1 2 low9 high9 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJG: ∀ t:Ix,
  dot 4 (utZ (Sum.inr 0)) (labels 1 2 low9 high9 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJH: ∀ t:Ix,
  dot 4 (utZ (Sum.inr 1)) (labels 1 2 low9 high9 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJI: ∀ t:Ix,
  dot 4 (utZ (Sum.inr 2)) (labels 1 2 low9 high9 t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem x4C (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 512:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low9 high9 1 2 9 4 4 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDJE
 ·exact uDJF
 ·exact uDJG
 ·exact uDJH
 ·exact uDJI
end
end ProximityPrize.SubmissionBinaryLower.ucG.R512x75
section UnitJClose53
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
theorem KcI (G U:K[X]) (sites:Finset L):kz0 G U sites<=(U.natDegree:ℤ):=by
 unfold kz0
 apply le_trans (b:=∑ x∈sites,(((U.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split<;>omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le
private theorem a8 (J U:K[X]) (j:ℕ) (jn:J≠0) (ys:U.Separable)
  (sites:Finset L):kz0 (J^(2^j)) U sites<=(J.natDegree:ℤ):=by
 unfold kz0
 apply le_trans (b:=∑ x∈sites,(((J.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split
  ·next pos =>
    have pos':0<((J ^ (2^j)).map jK).rootMultiplicity x:=by omega
    have jn':J.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr jn
    have hr:(((J ^ (2^j)).map jK).eval x)=0:=
     (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
      (pow_ne_zero _ jn))).mp pos'
    rw[Polynomial.map_pow,eval_pow] at hr
    have jz:(J.map jK).eval x=0:=by
     by_contra ne
     exact (pow_ne_zero _ ne) hr
    have jp:0<(J.map jK).rootMultiplicity x:=(rootMultiplicity_pos jn').mpr jz
    have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
    omega
  omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=J.map jK) sites).trans natDegree_map_le
structure Joint53 (H z y m:ℤ):Prop where
 direct:m<=y
 fine2048:2048<=H->2048*m<=524288+z
 fine512:512<=H->512*m<=524288+z
 fine256:256<=H->256*m<=524288+z
 fine:128<=H->128*m<=524288+z
 band66:H=32->y<=5504\/7424<y\/(5568<=y/\640*m<=2097152+261*y)
 uAho:H=32->y<=7040\/32768<=y\/(20*m<=11*y/\(y<=15744\/128*m<=24576+65*y))
 low6471:H=64->2304<y\/2*m<=y+8\/(768<=y/\256*m<=8768+129*y)
 ujm:H=64->y<=2304\/32768<=y\/(20*m<=11*y/\(y<=9344\/25*m<=13*y)/\2432<=y/\256*m<=9258+132*y)
 rev32:H=32->18624<=y->19200<=y\/3*m<=16834+y
 p32:H=32->(64<=y/\y<=12736/\1152*m<=8388608+164*y)\/(12800<=y/\y<=14016/\896*m<=6291456+149*y)\/
  (14080<=y/\y<=15104/\640*m<=4194304+138*y)\/(15168<=y/\y<=15744/\384*m<=2097152+131*y)\/
  (15808<=y/\y<=18560/\3*m<=16819+y)\/18624<=y
 p64:H=64->(128<=y/\y<=3072)\/(3200<=y/\y<=9344/\256*m<=8319+164*y)\/
  (9472<=y/\y<=10880/\3*m<=8319+y)\/11008<=y
 p128:H=128->(256<=y/\y<=768/\m<=278/\(y=256->m<=1))\/(1024<=y/\y<=3840/\2*m+160<=y)\/
  (4096<=y/\y<=6144/\2*m+z<=y+120)\/6400<=y
 p256:H=256->(y=512/\m<=1)\/(y=1024/\m<=64)\/(y=1536/\m<=172)\/
  (2048<=y/\y<=2560/\m<=266)\/(3072<=y/\y<=3584/\m<=698)\/(4096<=y/\y<=4608/\m<=698)\/5120<=y
 p512:H=512->(y=1024/\m<=1)\/(y=2048/\m<=128)\/(y=3072/\m<=205)\/
  (y=4096/\2*m+z<=2048)\/5120<=y
 p1024:H=1024->(y=2048/\z=0/\m<=1)\/4096<=y
 pow:1024<H->2048<=H
 pair1671:H=16->(32767<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y))/\(13520<=y\/448*m<=2097152+199*y)
 joint16:H=16->31000<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y)
 uAA3:H=32->y<=1408\/7104<=y\/(y=2048/\z=0)\/128*m<=17408+68*y
 medium68:H=32->y<=2432\/7040<y\/(2496<=y/\y<=7040/\4*m<=3*y)
 envelope64:H=64->y<=3072\/(y<=9344/\256*m<=9258+132*y)\/(9472<=y/\255*m<=12867+128*y)\/14336<=y
 uBOe:H=128->y<=512\/(y=768/\z=128/\m<=161)\/(y=1024/\z<=128/\m<=210)\/(y=1280/\z=256/\m<=249)\/(y=1536/\z<=256/\m<=316)\/(y=1792/\z=384/\m<=350)\/(y=2048/\z<=384/\m<=550/\4*m+z<=2200)\/(2304<=y/\2*m+1370<=y/\(y<=3840\/2*m+1460<=y))\/7936<=y
 middle128:H=128->y<=6144\/8192<=y\/(6400<=y/\2*m+2000<=y)
 envelope128:H=128->(y=512->m<=64)/\(y<=768\/4096<=y\/512*m<=28735+148*y\/(z=0/\((y=1536/\m<=532)\/(y=2048/\m<=834)\/(y=2560/\m<=560)\/(y=3072/\m<=1048)\/(y=3584/\m<=596))))/\(y<=3840\/5*m<=2*y+400\/8704<=y)
 pole256x73:H=256->y<=5120->z=0\/1024*m<=30783+139*y
 eleven73:2048<=H->4096<=H\/(y=4096/\m<=1)\/8192<=y
 tight32x74:H=32->y<=20928\/32768<=y\/(7552*m<=2097152+3771*y/\(25088<=y\/640*m<=4194304+138*y))
 upper16x74:H=16->34559<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y)
 narrow64x74:H=64->(y<=9856\/17280<=y\/(5*m<=17054+y/\1280*m<=4194304+266*y))/\
  (y<=12416\/14976<=y\/8*m<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/y=4*z+8192)
 triple64x73:H=64->3*m<=4550+y
 wedge73:H=128->y<=6144\/512*m<=28735+176*y\/8448<=y
 shape73:H=128->y<=4608\/12032<=y\/1000*m<=899376+246*y-276*z\/(10240<=y/\4*z+4096<=y)
 even32x75:H=32->y<=13440\/15808<=y\/128*m<=20320+65*y
 joint32x75:H=32->y<=19072\/26112<=y\/10*m<=37500+3*y\/8192<=y-4*z
 joint64x75:H=64->y<=6272\/16384<=y\/1408*m<=2097152+395*y\/4096<=y-4*z
 joint512x75:H=512->y<=4095\/4097<=y\/m<=609
 joint128x75:H=128->y<=4608\/10240<=y\/1000*m<=1112368+194*y-68*z
 joint128v75:H=128->y<=4608\/6145<=y\/m<=1484\/2048<=y-4*z
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem a7 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem usJ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=k3t (C A.eta) B.num B.den
  Joint53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (kz0 (A.secondG B) U sites):=by
 intro U
 have cap:=caps A B j J e jn en gd ed num sites
 refine ⟨KcI _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap.level1024,cap.pow,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=a8 J U j jn ys sites
  have hi:2048<=(2^j:ℕ):=by exact_mod_cast large
  have c:2048*J.natDegree<=524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=a8 J U j jn ys sites
  have hi:512<=(2^j:ℕ):=by exact_mod_cast large
  have c:512*J.natDegree<=524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=a8 J U j jn ys sites
  have hi:256<=(2^j:ℕ):=by exact_mod_cast large
  have c:256*J.natDegree<=524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=a8 J U j jn ys sites
  have hi:128<=(2^j:ℕ):=by exact_mod_cast large
  have c:128*J.natDegree<=524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro hh
  have hp:j=5:=a7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=5504
  ·left;omega
  right
  by_cases tl:7424<S.U.natDegree
  ·left;omega
  right
  refine ⟨by omega,?_⟩
  let c:=S.U.natDegree/128
  let M:=(16384+5*c+2*S.U.natDegree)/5
  have u:=f.uAu3 (by omega) (by omega) (5*c) 2 c 5 M (by unfold c;omega) rfl
    (by unfold c;omega) (by unfold c;omega) (by unfold M;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M u
  unfold M c at pay
  omega
 ·intro hh
  have hp:j=5:=a7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=7040
  ·left;omega
  right
  by_cases sm2:S.U.natDegree<=8384
  ·right
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16709+2*S.U.natDegree)/5
   have u0:=f.uAu3 (by omega) sm2 325 2 65 5 M (by decide) rfl (by decide)
     (by omega) (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(17304+67*S.U.natDegree)/127
   have u1:=f.ujm sep hd u0 65 920 67 127 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have pay:=bound B0 u1
   unfold B0 at pay
   omega
  have sm:¬S.U.natDegree<=8384:=sm2
  by_cases far:32768<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  by_cases ub8832:S.U.natDegree<=8832
  ·let M:=(16384+207+S.U.natDegree)/3
   have cut:=f.u1E hd 1 69 207 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16485+103*S.U.natDegree)/124
   have u1:=f.ujm sep hd u0 69 101 103 124 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(17681+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 69 1297 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases a9:S.U.natDegree<=15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(18946+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub18560:S.U.natDegree<=18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd u0 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  by_cases hi:S.U.natDegree<=2304
  ·obtain ⟨M,q,w⟩:=u57.Ke7 f sep hi
   have l:=bound M q
   omega
  omega
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2304
  ·left;omega
  right
  by_cases far:32768<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases mid69:S.U.natDegree<=2560
  ·obtain ⟨B0,u1,pay69⟩:=f.uDQF hd sep (by omega) mid69
   have v:=bound _ u1
   omega
  by_cases ub3072:S.U.natDegree<=3072
  ·have u0:=f.witness (unL.uAea emb f (by omega) (by omega))
   let B0:=(9087+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 12 895 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub9344:S.U.natDegree<=9344
  ·have u0:=f.witness (unL.kBO emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub10880:S.U.natDegree<=10880
  ·have u0:=f.witness (unL.kBS emb f (by omega) (by omega))
   let B0:=(11349+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 42 3157 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(12671+131*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 128 4479 131 256 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh lo
  have hp:j=5:=a7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:19200<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  let M:=(16834+S.U.natDegree)/3
  have cut:=f.u1E hd 1 150 450 3 M (by omega) (.inr ⟨by decide,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have v:=bound _ (f.witness cut)
  unfold M at v
  omega
 ·intro hh
  have hp:j=5:=a7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree<=12736
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have cut:=f.u8T hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree<=14016
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have cut:=f.u8T hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree<=15104
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have cut:=f.u8T hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree<=15744
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have cut:=f.u8T hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree<=18560
  ·left
   have v:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree<=3072
  ·left
   omega
  right
  by_cases l9344:S.U.natDegree<=9344
  ·left
   have v:=bound _ (f.witness (unL.kBO emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree<=10880
  ·left
   have v:=bound _ (f.witness (unL.kBS emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree<=768
  ·left
   have v:=bound _ (f.witness (unL.kCb emb f (by omega)))
   have v1:S.U.natDegree=256->kz0 (A.secondG B) U sites<=1:=by
    intro hy
    have vb:=bound _ (f.single (by omega) (by omega) (Ke4 _))
    omega
   omega
  right
  by_cases l3840:S.U.natDegree<=3840
  ·left
   have v:=bound _ (f.witness (unL.kCc emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree<=6144
  ·left
   have v:=bound _ (f.witness (unL.kCd emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=8:=a7 _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) YMA
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree<=512
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (YMO _))
   omega
  right
  by_cases l1024:S.U.natDegree<=1024
  ·left
   have v:=bound _ (f.witness (utN.kGL emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree<=1536
  ·left
   have v:=bound _ (f.witness (uk4.kGJ emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree<=2560
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.kGJ emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (utN.rank82 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree<=3584
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.kGG emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (u1Z.kBP emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree<=4608
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.kGG emb f ep (by omega)))
    omega
   by_cases miss:a.coeff 3=0
   ·have v:=bound _ (f.witness (utN.K3r emb f (by omega) (by omega) miss))
    omega
   have v:=bound _ (f.witness (u1Z.kBR emb f (by omega) (by omega) miss))
   omega
  right
  omega
 ·intro hh
  have hp:j=9:=a7 _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) YMz
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree<=1024
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (YMR _))
   omega
  right
  by_cases l2048:S.U.natDegree<=2048
  ·left
   have v:=bound _ (f.witness (utN.rank91 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree<=3072
  ·left
   have v:=bound _ (f.witness (uk4.kGH emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree<=4096
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.kGH emb f ep (by omega)))
    omega
   have jd:=f.jd
   have small:Cut S 1024:=by
    refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness small)
   omega
  right
  omega
 ·intro eq
  have h:j=4:=a7 _ 4 eq
  subst j
  exact ⟨K9e A B J e jn en gd ed num sites,KdA A B J e jn en gd ed num sites⟩
 ·intro eq
  have h:j=4:=a7 _ 4 eq
  subst j
  exact Ke5 A B J e jn en gd ed num sites
 ·intro eq
  have h:j=5:=a7 _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=1408
  ·left;omega
  right
  by_cases high:7104<=S.U.natDegree
  ·left;omega
  right
  by_cases flat:S.U.natDegree=2048/\S.e.natDegree=0
  ·left;constructor <;> omega
  right
  obtain ⟨M,mw,ml⟩:=u57.uAA3 f sep (by omega) (by omega) (by exact fun hy hz=>flat ⟨hy,hz⟩)
  have pay:=bound M mw
  omega
 ·intro eq
  have h:j=5:=a7 _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,_,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2432
  ·left;omega
  right
  by_cases bg:7040<S.U.natDegree
  ·left;omega
  right
  obtain ⟨M,mw,ml⟩:=f.uA8y sep (by omega) (by omega)
  have pay:=bound M mw
  exact ⟨by omega,by omega,by omega⟩
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases sm:S.U.natDegree<=3072
  ·left;omega
  right
  by_cases ub9344:S.U.natDegree<=9344
  ·have u0:=f.witness (unL.kBO emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  right
  by_cases far:14336<=S.U.natDegree
  ·right;omega
  left
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(10997+129*S.U.natDegree)/255
  have u1:=f.ujm sep hd u0 55 2805 129 255 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(12867+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (85*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by omega)
  have v:=bound _ u2
  unfold B1 at v
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases small:S.U.natDegree<=512
  ·left;omega
  right
  by_cases y768:S.U.natDegree=768
  ·left
   have val:=bound _ (f.witness (ut4.kVw emb f (by omega) 161 1 70 510 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1024:S.U.natDegree=1024
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.kVw emb f ep 210 2 77 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (utT.KdK emb f (by omega) (by omega)))
   omega
  right
  by_cases y1280:S.U.natDegree=1280
  ·left
   have val:=bound _ (f.witness (ut4.kVw emb f (by omega) 249 2 76 505 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1536:S.U.natDegree=1536
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.kVw emb f ep 316 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (u1Z.kBU emb f (by omega) (by omega)))
   omega
  right
  by_cases y1792:S.U.natDegree=1792
  ·left
   have val:=bound _ (f.witness (ut4.kVw emb f (by omega) 350 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y2048:S.U.natDegree=2048
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.kVw emb f ep 422 4 91 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   by_cases miss:a.coeff 3=0
   ·have val:=bound _ (f.witness (utN.K3q emb f (by omega) (by omega) miss))
    omega
   have val:=bound _ (f.witness (u1Z.kBN emb f (by omega) (by omega) miss))
   omega
  right
  by_cases big:7936<=S.U.natDegree
  ·right;omega
  left
  have val:=bound _ (f.witness (ut4.kVx emb f (by omega) (by omega)))
  split at val <;> omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  ·left;omega
  right
  by_cases high:8192<=S.U.natDegree
  ·left;omega
  right
  have lower:6400<=S.U.natDegree:=by omega
  have upper:S.U.natDegree<=7936:=by omega
  refine ⟨by omega,?_⟩
  by_cases ep:0<S.e.natDegree
  ·have val:=bound _ (f.witness (ut4.kVw emb f ep ((S.U.natDegree-2000)/2) 15 169 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases h:S.U.natDegree=6656
  ·have val:=bound _ (f.witness (f.uAg4 ge h))
   omega
  by_cases h:S.U.natDegree=7168
  ·have val:=bound _ (f.witness (f.uAg5 ge h))
   omega
  have val:=bound _ (f.witness (f.uAg6 ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  refine ⟨?_,?_,?_⟩
  ·intro eq512
   have v:=bound _ (f.witness (uzx.KdL emb f (by omega) (by omega)))
   omega
  ·by_cases lo:S.U.natDegree<=768
   ·left;omega
   right
   by_cases hi:4096<=S.U.natDegree
   ·left;omega
   right
   by_cases ep:0<S.e.natDegree
   ·left
    have v:=bound _ (f.witness (uk4.kGE emb f ep (by omega)))
    omega
   have e0:S.e.natDegree=0:=by omega
   by_cases q:S.U.natDegree<=1024
   ·left
    have v:=bound _ (f.witness (utN.rank72 emb f e0 (by omega)))
    omega
   right
   refine ⟨by omega,?_⟩
   by_cases q3:S.U.natDegree=1536
   ·left
    have v:=bound _ (f.witness (f.uCMz e0 q3))
    omega
   right
   by_cases q4:S.U.natDegree=2048
   ·left
    by_cases miss:a.coeff 3=0
    ·have v:=bound _ (f.witness (utN.K3q emb f e0 (by omega) miss))
     omega
    have v:=bound _ (f.witness (u1Z.kBN emb f e0 (by omega) miss))
    omega
   right
   by_cases q5:S.U.natDegree=2560
   ·left
    have v:=bound _ (f.witness (f.uAzf e0 q5))
    omega
   right
   by_cases q6:S.U.natDegree=3072
   ·left
    have v:=bound _ (f.witness (f.uCM0 e0 q6))
    omega
   right
   have v:=bound _ (f.witness (f.uAzg e0 (by omega)))
   omega
  ·by_cases lo:S.U.natDegree<=3840
   ·left;omega
   right
   by_cases hi:S.U.natDegree<=8192
   ·left
    have v:=bound _ (f.witness (ut4.across emb f (by omega) hi))
    omega
   by_cases eq73:S.U.natDegree=8448
   ·left
    have ab:0<S.e.natDegree:=by omega
    have v:=bound _ (f.witness (ut4.kVw emb f ab 2960 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   right;omega
 ·intro hh lim73
  have hp:j=8:=a7 _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) YMA
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases ep:0<S.e.natDegree
  ·right
   have v:=bound _ (f.witness (uk4.kGG emb f ep (by omega)))
   omega
  left;omega
 ·intro large
  by_cases hi:12<=j
  ·left
   have big:(2:ℕ)^12<=2^j:=Nat.pow_le_pow_right (by decide) hi
   omega
  right
  have hp:j=11:=by
   by_contra b
   have small:(2:ℕ)^j<=2^10:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 11 J e jn en gd ed num sites kVA kVz 256
   (by decide) (udv emb kVA 12 (by decide) (by decide +kernel)) kVB
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (8192*S.e.natDegree+4096) (8192*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<8192
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (kVC _))
   omega
  right;omega
 ·intro eq
  have hp:j=5:=a7 _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases lo:S.U.natDegree<=20928
  ·left;omega
  right
  by_cases hi:32768<=S.U.natDegree
  ·left;omega
  right
  have bot:20992<=S.U.natDegree:=by omega
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  have cc:128*c<=S.U.natDegree/\S.U.natDegree<128*c+128:=by unfold c;omega
  constructor
  ·have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16384+768+S.U.natDegree)/3
   have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(24576+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(16384+59*c+29*S.U.natDegree)/59
   have u2:=f.ujm sep hd u1 c (59*c) 29 59 B1 dc
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by omega)
   have h:=bound _ u2
   unfold B1 at h;omega
  by_cases h:25088<=S.U.natDegree
  ·left;omega
  right
  have u:=f.witness (uAoE.K9k emb f bot (by omega))
  have pay:=bound _ u
  omega
 ·intro eq
  have h:j=4:=a7 _ 4 eq
  subst j
  exact K9d A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  obtain ⟨M,w,_,a1,a2⟩:=Frame.uBPV f
  have val:=bound _ w
  constructor
  ·clear a2;omega
  ·clear a1;omega
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  obtain ⟨M,w,t,_⟩:=Frame.uBPV f
  have val:=bound _ w
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  ·left;omega
  right
  by_cases high:8448<=S.U.natDegree
  ·right;omega
  left
  have hh73:S.U.natDegree<=8192:=by omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (ut4.kVw emb f ep ((28735+176*S.U.natDegree)/512) 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases t:S.U.natDegree=6656
  ·have v:=bound _ (f.witness (f.uAg4 ge t))
   omega
  by_cases t:S.U.natDegree=7168
  ·have v:=bound _ (f.witness (f.uAg5 ge t))
   omega
  by_cases t:S.U.natDegree=7680
  ·have v:=bound _ (f.witness (f.uAg6 ge t))
   omega
  have v:=bound _ (f.witness (ut4.kVy emb f ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have q:=uxY.pass emb f (B.den.natDegree:ℤ) (U.natDegree:ℤ) (kz0 (A.secondG B) U sites)
    ((U.natDegree:ℤ)-4*(B.den.natDegree:ℤ)) (by omega) (by omega) (by omega)
    (by intro dv;omega) (fun i ci=>bound i (f.witness ci)) (by intros;omega)
  unfold uxY.Shape at q
  omega
 ·intro hh
  have hp:j=5:=a7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases lo:S.U.natDegree<=13440
  ·left;omega
  by_cases hi:15808<=S.U.natDegree
  ·right;left;omega
  right;right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  have a9:S.U.natDegree<=15744:=by omega
  let M:=(16384+369+S.U.natDegree)/3
  have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(16687+84*S.U.natDegree)/121
  have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(18946+67*S.U.natDegree)/128
  have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  let B2:=(20320+65*S.U.natDegree)/128
  have u3:=f.ujm sep hd u2 123 3936 65 128 B2 (by omega)
   (by unfold B1;omega) (by unfold B2;omega) (by decide) (by decide)
   (by unfold B2;omega) (by decide)
  have v:=bound _ u3
  unfold B2 at v
  omega
 ·intro hh
  have hp:j=5:=a7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) kl0
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  change B.den.natDegree=32*S.e.natDegree at dz
  by_cases sm:S.U.natDegree<=19072
  ·left;omega
  by_cases lg:26112<=S.U.natDegree
  ·right;left;omega
  by_cases vv:128*S.e.natDegree+8192<=S.U.natDegree
  ·right;right;right;omega
  right;right;left
  have enough75 (ht:Cut S ((37500+3*S.U.natDegree)/10)):10*kz0 (A.secondG B) U sites<=37500+3*(U.natDegree:ℤ):=by
   have:=bound _ (f.witness ht)
   omega
  apply enough75
  obtain le|lt:=le_or_gt a.natDegree S.e.natDegree
  ·have rk:∀b c:K,b≠0->umB.Test 128 (umB.shape (linear emb high5) (linear emb low5) b c):=by
    intro b c n
    simpa only [umB.km7,map_one,map_zero,one_mul,zero_mul,add_zero] using
     umB.km9 emb 1 0 0 0 (Or.inl one_ne_zero) b c n
   exact umB.kZh f hd le rk (10*S.e.natDegree) 10 (by omega) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨k,pd⟩:=Nat.exists_eq_add_of_le lt.le
  by_cases gg:¬8∣k
  ·let Q:=a/S.e
   let rem:=a%S.e
   have div:S.e*Q+rem=a:=EuclideanDomain.div_add_mod a S.e
   have rd:rem.natDegree<S.e.natDegree:=natDegree_mod_lt a (by omega)
   have nd:(S.e*Q).natDegree=a.natDegree:=by
    rw[eq_sub_of_add_eq div]
    exact natDegree_sub_eq_left_of_natDegree_lt (by omega)
   have qn:Q≠0:=by intro z;rw[z,mul_zero,natDegree_zero] at nd;omega
   rw[natDegree_mul f.en qn] at nd
   have qd:Q.natDegree=k:=by omega
   obtain ⟨c,u,v,w,ne,top⟩:=umB.kmk Q (linear emb high5) (by omega) (by rwa[qd])
   apply umB.km8 f hd Q rem div rd.le (by omega) _ (10*a.natDegree) 10
    (by omega) (by decide) (by decide) (by omega) (by omega)
   rw[top]
   exact umB.km9 emb c u v w ne
  obtain ⟨u,v⟩:=umB.kml f hd k 203 pd (by omega) (by omega)
  by_cases g:¬16∣k
  ·exact umB.kxY u v 9 15 1023 57 _ 4 (k/8) rfl (by omega) (by use k/16;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
  by_cases g':¬32∣k
  ·exact umB.kxY u v 8 7 2047 40 _ 3 (k/16) rfl (by omega) (by use k/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact umB.kxY u v 11 3 4095 31 _ 2 (k/32) rfl (by omega) (by use k/64;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 ·intro hh
  have hp:j=6:=a7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) kl1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  change B.den.natDegree=64*S.e.natDegree at dz
  by_cases sm:S.U.natDegree<=6272
  ·left;omega
  by_cases lg:16384<=S.U.natDegree
  ·right;left;omega
  by_cases vv:256*S.e.natDegree+4096<=S.U.natDegree
  ·right;right;right;omega
  right;right;left
  have enough75 (ht:Cut S ((2097152+395*S.U.natDegree)/1408)):1408*kz0 (A.secondG B) U sites<=2097152+395*(U.natDegree:ℤ):=by
   have:=bound _ (f.witness ht)
   omega
  apply enough75
  obtain le|lt:=le_or_gt a.natDegree S.e.natDegree
  ·exact umB.kZh f hd le (umB.rank72 emb) (22*S.e.natDegree) 11 (by omega) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨k,pd⟩:=Nat.exists_eq_add_of_le lt.le
  obtain ⟨u,v⟩:=umB.kxZ f hd k 63 pd (by omega) (by omega)
  by_cases g:¬2∣k
  ·exact umB.kxY u v 12 31 255 105 _ 5 k rfl (by omega) (by use k/2;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
  by_cases g':¬4∣k
  ·exact umB.kxY u v 13 15 511 86 _ 4 (k/2) rfl (by omega) (by use k/4;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
  by_cases g'':¬8∣k
  ·exact umB.kxY u v 13 7 1023 62 _ 3 (k/4) rfl (by omega) (by use k/8;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact umB.kxY u v 9 3 2047 31 _ 2 (k/8) rfl (by omega) (by use k/16;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 ·intro hh
  have hp:j=9:=a7 _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) YMz
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=4095
  ·left;omega
  right
  by_cases lg:4097<=S.U.natDegree
  ·left;omega
  right
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.kGH emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (R512x75.x4C emb f (by omega) (by omega)))
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have q:=uxY.pass emb f (B.den.natDegree:ℤ) (U.natDegree:ℤ) (kz0 (A.secondG B) U sites)
    4096 (by omega) (by omega) (by omega)
    (by intro dv;omega) (fun i ci=>bound i (f.witness ci)) (by intros;omega)
  unfold uxY.Shape at q
  omega
 ·intro hh
  have hp:j=7:=a7 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) YMt
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=4608
  ·left;omega
  right
  by_cases lg:6145<=S.U.natDegree
  ·left;omega
  right
  by_cases vv:512*S.e.natDegree+2048<=S.U.natDegree
  ·right;omega
  left
  have hd:(linear emb high7).natDegree=4096:=udv emb high7 12 (by decide) (by decide +kernel)
  obtain ⟨e0,e1⟩:=f.u4e hd (by decide) 12 (by omega)
  have hi:Axis S 1 0 12 0 4096:=
   ⟨⟨1,one_ne_zero,natDegree_one,e0⟩,⟨_,by intro e;rw[e,natDegree_zero] at hd;omega,hd,e1⟩⟩
  have lo {v:ℕ} (h:S.U.natDegree=512*S.e.natDegree+v):Axis S 0 512 0 (512*S.e.natDegree) v:=
   (f.axes (c:=_) rfl h le_rfl).2
  apply bound 1484
  apply f.witness
  by_cases eq:S.U.natDegree=512*S.e.natDegree+256
  ·exact umB.kxY hi (lo eq) 19 15 255 169 _ 4 1 rfl rfl (by decide) (by decide)
     (by decide) (by rw[f.len];decide) (by omega) (by decide)
  by_cases eq':S.U.natDegree=512*S.e.natDegree+1024
  ·exact umB.kxY hi (lo eq') 17 3 1023 60 _ 2 1 rfl rfl (by decide) (by decide)
     (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have v:S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1536:=by omega
  rcases v with h|h
  ·exact umB.kxY hi (lo h) 20 7 511 114 _ 3 1 rfl rfl (by decide) (by decide)
     (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact umB.kxY hi (lo h) 20 7 511 114 _ 3 3 rfl rfl (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
