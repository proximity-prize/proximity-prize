import ProximityPrize.SubmissionBinaryLower.UnitChain72
import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.CashKernel70
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
import ProximityPrize.SubmissionBinaryLower.CashHit70
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section ProofsUnitRate72
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 430000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY

theorem Ibc (D:Mt) (c:ℕ) (sm:c≤D.n0):
 (0:ℤ)≤udI.AOj.BNY D 1 1 1 0 c 8∧
 udI.AOj.BNY D 1 1 1 0 D.n0 8≤
 udI.AOj.BNY D 1 1 1 0 c 8+136490*((D.n0:ℤ)-c):=by
 unfold udI.AOj.BNY
 simp only[if_true,if_false,if_neg (show ¬((8:ℤ)=11∧42000<udI.AOj.KG D) by omega),if_pos (show (8:ℤ)=8 from rfl)]
 omega
noncomputable def uwb (D:Mt):ℤ:=
 345566128000-1100000*((D.Mg:ℤ)-5242874)-20000*(B9K D 1 1 1:ℤ)-
  1433000*D.n0-1403000*D.n1+1346750*D.n3-udI.AOj.BNY D 1 1 1 0 D.n0 8
def Jik (D:Mt):Prop:=
 0<uwb D∧D.n0+D.n1+D.n3≤16500∧
 uwb D+8000*((D.n0:ℤ)+D.n1+D.n3)≤237000000+90*(B9K D 1 1 1:ℤ)∧
 uwb D+8000*((D.n0:ℤ)+D.n1+D.n3)≤283000000

theorem S7t (l c:ℕ) (ps:Jik D) (sm:c≤D.n0) {B:ℕ}
  (ofr:MtD l c B):
  ∃s:ℤ,udI.AOj.IEG D (2*(l+2401)) s (B-7651)∧
   udI.AOj.rate D 1 1 1 0 (l+2401) s c:=by
 obtain ⟨a,r,lr,AFp,low,lower,mid,AYb,high⟩:=ofr
 obtain ⟨base,ex,p,q⟩:=ps
 have hx:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 have ub:=(Ibc D D.n0 le_rfl).1
 have wh:=D.ARc
 unfold wY at wh
 have facts:∃y w:ℤ,ulC (y-a) w B c∧
    1000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*(l+2401))-2*1479061-1048575)≤
    1000*w+760000+2726*((D.n0:ℤ)+D.n1+D.n3)∧
    uwb D+8000*((D.n0:ℤ)+D.n1+D.n3)≤10000*(y-430000):=by
  by_cases g:396000≤B9K D 1 1 1
  ·refine ⟨458300,498598+2*r,high,?_,by clear * - q;omega⟩
   unfold N47.H
   unfold uwb at base
   clear * - wh g lr base ub
   omega
  by_cases h:280000≤B9K D 1 1 1
  ·refine ⟨457264,500707+2*r,AYb,?_,OC p g⟩
   unfold N47.H
   unfold uwb at base
   clear * - wh h lr base ub
   omega
  by_cases k:168000≤B9K D 1 1 1
  ·refine ⟨456220,502744+2*r,mid,?_,OC p h⟩
   unfold N47.H
   unfold uwb at base
   clear * - wh k lr base ub
   omega
  by_cases j:77000≤B9K D 1 1 1
  ·refine ⟨455212,504398+2*r,lower,?_,OC p k⟩
   unfold N47.H
   unfold uwb at base
   clear * - wh j lr base ub
   omega
  refine ⟨454393,505798+2*r,low,?_,OC p j⟩
  unfold N47.H
  unfold uwb at base
  clear * - wh lr base ub
  omega
 obtain ⟨y,w,AOE,hw,O7⟩:=facts
 obtain ⟨N,hN,s,d,m,e,x,b,p',u1,u2,u3,u4,u5,ka,lv⟩:=
  AOE ((D.n0:ℤ)+D.n1+D.n3) (by clear * - sm;omega) (by clear * - ex;omega)
 unfold udI.AOj.IEG udI.AOj.KG udI.AOj.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=ByU D
  clear * - hN u v
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,b,p',u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - hw u4;omega
 ·clear * - u5;omega
 have dec:=(Ibc D c sm).2
 clear * - O7 ka sm AFp dec
 unfold uwb at O7
 omega
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitRate72

section ProofsFlexCuts60
section UnitScalarCash65
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem S7s (t n m v τ tags ℓ o:ℤ)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291180000000)
  (pn:0≤n) (pm:0≤m) (pv:0≤v) (pt:0≤tags) (qn:ℓ≤n)
  (Kw:11*v≤7*t-2097166+8*(n+m))
  (Yw:10*v+o≤7*t-2097166+8*(n+m))
  (Bv8:2*ℓ≤n+2) (quarter:4*ℓ≤n+300) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295936000000)
  (dτ:τ≤t)
  (KG:4300000000000≤349856128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  173000≤t∧t≤373600∧
  4600919802+39550*v+5200*o+202775*0+277250*0+53881*0+
    318425*0+63481*0+215861*ℓ+215861*0<19594*t+18189*m+85721*0+21389*n∧
  21*(ℓ+0)+8*(0+0)+2*0+4≤129800∧
  21*(ℓ+0)+8*(0+0)+2*0+4+t+4*n+2*m+2*0+4*0+0+0≤476200∧
  7098840+4*n+2*m+2*0+4*0+0+0≤7147780+t∧
  t+2*(4*n+2*m+2*0+4*0+0+0)+4*0+17*0+0≤663917:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitScalarCash65

section UnitBlendCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem SkT (t n m v τ tags ℓ o:ℤ)
  (pn:0≤n) (pm:0≤m) (pv:0≤v) (pt:0≤tags) (qn:ℓ≤n)
  (Kw:11*v≤7*t-2097166+8*(n+m))
  (Yw:10*v+o≤7*t-2097166+8*(n+m))
  (pl:0≤ℓ) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295936000000)
  (dτ:τ≤t)
  (m5:904133*t+2254000*n+1127000*m-1068800*v<287931000000)
  (sh:1000*t+1278*(2*n+m)≤317876000+1210*v)
  (δ:ℤ) (pos:0≤δ) (gl:2*ℓ≤n+δ)
  (KG:4300000000000+1600000000*δ≤349856128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  ℓ+0≤1476660∧0≤(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v))∧(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v))+8*(0+0-0)≤15100000∧
  104*(1048575+0)+24*t+80*(0+0-0)+500≤8*(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v))∧
  (4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+200+324*(1048575+0)+360*(0+0-0)<36*(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v))+23999900∧
  10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+4000000+3056400*(1048575+0)+2256800*(0+0-0)+240000*t<364000*(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v))∧
  2*(10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+4000000+3056400*(1048575+0)+2256800*(0+0-0)+240000*t)<2*(364000*(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v)))+15999*((1048575+0)-3*t-6)∧
  100*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+80000+36321*(1048575+0)+32562*(0+0-0)+2400*t<4020*(2*(4*1048575+t-4*0-0-5*0)+4*1476660-4*ℓ-4*0+t-(318675+v))+439*(2*(1048575+0)-3*t-6):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitBlendCuts60

section UnitFlexCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem SkU (t n m v τ tags ℓ δ:ℤ)
  (pn:0≤n) (pm:0≤m) (pv:0≤v) (pt:0≤tags) (qn:ℓ≤n)
  (Kw:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295936000000)
  (dτ:τ≤t)
  (re:1000000*t+2457319*n+1228544*m-1085106*v-63156*τ+50796*(tags-v)<301808505032)
  (K9:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ+31034*(tags-v)<295767000000)
  (sh:1000*t+1278*(2*n+m)≤317876000+1210*v)
  (MG:ℓ=0∨4*ℓ+t≤318675+2*v)
  (pos:0≤δ) (XC:2*ℓ≤n+δ)
  (Ahe:ℤ) (gpos:0≤Ahe) (pad:160*ℓ≤Ahe+48*n+12000) (EYB:160*ℓ≤Ahe+48*n-40*δ+12000)
  (KG:((if n+m+v≤7707∧n-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤349856128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (230100*t+18973*n+284273*m+10000*tags+832128*ℓ<
    272500*v+10000*τ+70826020776+1800*Ahe)∧
  (723240*t+758268*m+3617460*ℓ+(if Ahe=0 then 0 else 3600*n)<
    681732*n+966375*v+227505235041+6300*Ahe)∧
  (8393997*t+10986960*m+34312320*ℓ<
    3013040*n+12400000*v+2837154453969):=by
  split_ifs at KG with h
  ·rcases MG with MG|MG<;>refine ⟨?_,?_,?_⟩<;>first | linarith | (split<;>linarith)
  have cases:7708≤n+m+v∨δ+133≤n:=by omega
  rcases cases with ZU|many<;>rcases MG with MG|MG<;>refine ⟨?_,?_,?_⟩<;>first | linarith | (split<;>linarith)
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexCuts60
end ProofsFlexCuts60

section ProofsCashTotal70
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.ABT)):ℝ)
local notation "p₀" => (Axz t.P t.Q (target D) (A7O D T))
local notation "pZ" => (Axz t.P t.Q (target D) (DE4 D))
local notation "kt" => (B9F W₀ t.PI.G H₀ a h₀ t.P t.Q p₀)
theorem SCH (he:t.PI.e=13∨t.PI.e=14) (safe:t.HZS):
  let z:ℝ:=ueJ t.PI.e
  let n:ℝ:=Fintype.card (↥t.ABT)
  let p:=Axz t.P t.Q (target D) (A7O D T)
  let η:ℝ:=ue3 t.PI.e
  let Cda:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*CHP H₀ 4 t.Q+6*(z/n)*η*ByN t.W p+29*Cda-3*(η+3)^2*Cda+
  uhc t.PI.e*(t.PI.G:ℝ)-
  ((t.PI.e:ℝ)*(H₀:ℕ)+4*t.PI.J-4*t.PI.e*(W₀:ℕ))-
  3*(z/n)^2*(3*CHP H₀ 4 t.Q+2*n*t.PI.G+2*ByN t.W p+n*(Cda+D.n0)+Dbf W₀ t.Q)+uc2 t.PI.e/n*ByN t.W pZ-FET t.PI.e*(D.n0:ℝ)≤
   (∑x∈AB9 t.W,t.uk6 x)+(∑x∈AB9 t.W,t.BTo x):=by
  intro z n p η Cda
  simp only[uk6,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.LYl,t.GZN,t.HTM]

  have KX:=Finset.sum_le_sum (s:=AB9 t.W) (fun x _=>t.S16 he safe x)
  have step:=t.frame.IED t.W t.ig t.ih p (fun u=>token D u+Bhb D u)
  simp only[Nat.cast_add,Finset.sum_add_distrib,t.HTM,M7G t.W t.inc] at step
  have b:=mul_le_mul_of_nonneg_left step (by positivity:0≤3*(z/n)^2)
  simp only[Finset.sum_add_distrib,←Finset.mul_sum,M7G t.W t.inc] at KX
  unfold z
  unfold ByN at b
  unfold ByN
  dsimp only[n,Cda,p] at*
  linarith only [KX,b,t.HUx]

theorem uj4 (sd:CiQ D T r U ℓ t.P t.Q) (he:t.PI.e=13∨t.PI.e=14) (Ahe:ℝ)
 (safe:t.HZS) (q:ℕ) (upper:Ahe≤8*((ℓ:ℝ)-q)-(D.n0:ℝ)*8/20)
 (O7:∀i:↥t.ABT,(1476660:ℝ)-q≤∑j:I,((p₀ (some (jJ j)) i:ℝ)+(pZ (some (jJ j)) i:ℝ))):
 let z:=ueJ t.PI.e
 let η:=ue3 t.PI.e
 let ax:=CMJ D T ℓ
 uc2 t.PI.e/8*Ahe+uc2 t.PI.e*(D.n0:ℝ)*8/160≤uc2 t.PI.e/n₀*ByN t.W pZ+
  (6*(z/n₀)*η-6*(z/n₀)^2)*(ByN t.W p₀-n₀*ax):=by
 intro z η ax
 have b(i:↥t.ABT):(1476660:ℝ)-q≤∑x∈AB9 t.W,((p₀ x i:ℝ)+(pZ x i:ℝ)):=by
  rw[Eq7 t.inc _ (by simp[Axz]) (fun x off=>by simp[Axz,u7v D T off,u7T D off])]
  exact O7 i
 have p:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
 rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm] at p
 simp only [Finset.sum_add_distrib] at p
 have m:n₀*(1476660-q)≤ByN t.W p₀+ByN t.W pZ:=p
 have np:(70000000:ℝ)≤n₀:=by rw[Fintype.card_coe];exact_mod_cast (show 70000000≤t.ABT.card from t.n)
 have nn:0<n₀:=by linarith only[np]
 have r:uc2 t.PI.e/n₀≤6*(z/n₀)*η-6*(z/n₀)^2:=by
  rw[Fintype.card_coe] at np nn ⊢
  rcases he with e|e<;>norm_num[z,η,ueJ,ue3,uc2,e]<;>field_simp<;>linarith only[np]
 have w:=mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (t.JrD sd))
 have up:=MtK t.PI.e
 have g:=mul_le_mul_of_nonneg_left m (show 0≤uc2 t.PI.e/n₀ by positivity)
 have k:uc2 t.PI.e/n₀*n₀=uc2 t.PI.e:=div_mul_cancel₀ _ nn.ne'
 dsimp only[ax]
 rw[←mul_assoc,k] at g
 have u:uc2 t.PI.e/n₀*(n₀*CMJ D T ℓ)=uc2 t.PI.e*(1476660-(ℓ:ℝ)):=by
  have dz:YX D T=0:=by rw[safe.1];simp[YX]
  rw[←mul_assoc,k,CMJ,dz,Nat.cast_zero,sub_zero]
 linarith only[g,w,u,mul_le_mul_of_nonneg_left upper up.le]

theorem HaL (sd:CiQ D T r U ℓ t.P t.Q) (he:t.PI.e=13∨t.PI.e=14) (Ahe budget:ℝ)
 (valid:t.D1c ℓ Ahe)
 (ax0:0≤CMJ D T ℓ) (ax1:CMJ D T ℓ≤1476660)
 (width:b+T.natDegree≤10664) (hht:H₀≤4587696)
 (bound:(∑x∈AB9 t.W,t.uk6 x)+(∑x∈AB9 t.W,t.BTo x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ t.PI.e
 let η:ℝ:=ue3 t.PI.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 let ax:=CMJ D T ℓ
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-uc2 t.PI.e/8*Ahe+(if t.PI.e=14∧Ahe≠0 then (4:ℝ)/25*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.PI.e*t.PI.G+
  ((t.PI.e:ℝ)*ht+4*t.PI.J-4*t.PI.e*w)+70+(t.PI.G:ℝ)/100000:=by
 by_cases paidZero:Ahe=0
 ·simp only[paidZero,mul_zero,sub_zero,add_zero,ne_eq,not_true_eq_false,and_false,if_false]
  exact t.LXe _ _ ax0 ax1 (t.JrD sd) width hht ((le_add_of_nonneg_right
   (Finset.sum_nonneg (fun x _=>t.M1b x))).trans bound)
 obtain ⟨safe,q,upper,O7⟩:=valid.resolve_left paidZero
 intro w ht z η r ax
 have p:=(t.SCH he safe).trans bound
 have RA:=t.uj4 sd he Ahe safe q upper O7
 have ne:70000000≤n₀:=by rw[Fintype.card_coe];exact_mod_cast (show 70000000≤t.ABT.card from t.n)
 have low:0≤2097152-(D.n0:ℝ)-D.n1+D.n0:=by
  have k:=D.BMA
  norm_num[N] at k
  have nn:(D.n1:ℝ)≤2097152:=by exact_mod_cast (by omega:D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1+D.n0≤2097152:=by linarith
 apply M4r z η (Fintype.card (↥t.ABT)) w ht t.PI.G _
   (n₀*ax) _ ax r _
   (by unfold z ueJ;split_ifs<;>norm_num) (by unfold z ueJ;split_ifs<;>norm_num)
   (by unfold η ue3;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.LYm le_rfl
 ·norm_num only [CHP,Dbf,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η ax
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have offset:(if t.PI.e=14∧Ahe≠0 then (4:ℝ)/25*D.n0 else 0)=
      FET t.PI.e*(D.n0:ℝ)-uc2 t.PI.e*(D.n0:ℝ)*8/160:=by
   rcases he with h|h<;>norm_num[h,paidZero,FET,uc2]<;>ring
  rw[offset]
  linear_combination (norm:=ring_nf) p+RA<;>exact le_rfl
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsCashTotal70

section ProofsTopFour72
set_option maxHeartbeats 1500000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
open scoped Classical BigOperators
open Finset
variable {I:Type} [Fintype I]
local notation "J" => Fin 14
local notation "S" => J → I
local notation "N" => (Fintype.card I:ℝ)
private def charge (k:I→I→ℝ) (x:S):ℝ:=
 (∑a,∑b∈univ.erase a,k (x a) (x b))
private theorem C2U (k:I→I→ℝ) (sym:∀i j,k i j=k j i) (x:S) (a:J) (i:I):
 let row:=fun i:I=>(∑b∈univ.erase a,k i (x b))
 charge k (Function.update x a i)-charge k x=2*(row i-row (x a)):=by
 intro row
 unfold charge row
 let y:=Function.update x a i
 have u:y a=i:=Function.update_self _ _ _
 have v (b:J) (hb:b∈univ.erase a):y b=x b:=Function.update_of_ne (mem_erase.mp hb).1 _ _
 have term (b:J) (hb:b∈univ.erase a):
  (∑c∈univ.erase b,k (y b) (y c))-(∑c∈univ.erase b,k (x b) (x c))=k i (x b)-k (x a) (x b):=by
  have h:a∈univ.erase b:=mem_erase.mpr ⟨(mem_erase.mp hb).1.symm,mem_univ _⟩
  rw[v b hb,←sum_erase_add _ _ h,←sum_erase_add _ (fun c=>k (x b) (x c)) h,u]
  have eq:(∑c∈(univ.erase b).erase a,k (x b) (y c))=
      ∑c∈(univ.erase b).erase a,k (x b) (x c):=by
   refine sum_congr rfl fun c hc=>?_
   rw[v c (mem_erase.mpr ⟨(mem_erase.mp hc).1,mem_univ _⟩)]
  rw[eq,sym i,sym (x a)];ring
 have q:=sum_congr (s₁:=univ.erase a) rfl term
 rw[sum_sub_distrib,sum_sub_distrib] at q
 have r:(∑b∈univ.erase a,k (y a) (y b))=∑b∈univ.erase a,k i (x b):=by
  refine sum_congr rfl fun b hb=>?_
  rw[u,v b hb]
 have ha:a∈(univ:Finset J):=mem_univ _
 have l₁:=sum_erase_add univ (fun a=>∑b∈univ.erase a,k (y a) (y b)) ha
 have l₂:=sum_erase_add univ (fun a=>∑b∈univ.erase a,k (x a) (x b)) ha
 change charge k y-charge k x=_
 unfold charge
 linarith only[q,r,l₁,l₂]
/--Each row of a minimizing sample has cost at most Bms the number
of other CxO times the mean. Normalize the row against all substitutions. -/
theorem select (pos:0<Fintype.card I) (k:I→I→ℝ) (sym:∀i j,k i j=k j i)
 (nn:∀i j,0≤k i j) (tri:∀i j l,min (k i l) (k j l)≤k i j):
 ∃x:S,∀a:J,(∑b∈univ.erase a,k (x a) (x b))≤26*(1/N)^2*(∑i,∑j,k i j):=by
 classical
 have p:0<N:=by exact_mod_cast pos
 haveI:Nonempty I:=Fintype.card_pos_iff.mp pos
 obtain ⟨x,_,opt⟩:=exists_min_image univ (charge k) univ_nonempty
 refine ⟨x,fun a=>?_⟩
 let D:=univ.erase a
 let row:=fun i:I=>∑b∈D,k i (x b)
 let r:=row (x a)
 have good(i:I):r≤row i:=by
  have z:=C2U k sym x a i
  change _=2*(row i-r) at z
  linarith only[z,opt _ (mem_univ (Function.update x a i))]
 have Kj:0≤∑i,∑j,k i j:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>nn _ _
 change r≤_
 by_cases h:0<r
 case neg=>exact (le_of_not_gt h).trans (by positivity)
 let w:=fun i b=>k i (x b)/row i
 have wp (i b):0≤w i b:=div_nonneg (nn _ _) (h.le.trans (good i))
 have Kw (i b):r*w i b≤k i (x b):=by
  refine (mul_le_mul_of_nonneg_right (good i) (wp i b)).trans ?_
  rw[show w i b=_ from rfl,mul_div_cancel₀ _ (h.trans_le (good i)).ne']
 have mass (i:I):(∑b∈D,w i b)=1:=by
  unfold w
  rw[←sum_div]
  exact div_self (h.trans_le (good i)).ne'
 have KX (i j:I):r*(∑b∈D,w i b*w j b)≤2*k i j:=by
  calc
   _≤∑b∈D,k i j*(w i b+w j b):=by
     rw[mul_sum]
     apply sum_le_sum
     intro b _
     rw[mul_add]
     have pn:=mul_nonneg (nn i j) (wp i b)
     have qn:=mul_nonneg (nn i j) (wp j b)
     rcases min_le_iff.mp (tri i j (x b)) with l|l
     ·rw[←mul_assoc]
      exact le_add_of_nonneg_of_le pn (mul_le_mul_of_nonneg_right ((Kw i b).trans l) (wp j b))
     rw[mul_comm (w i b),←mul_assoc]
     exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ((Kw j b).trans l) (wp i b)) qn
   _=2*k i j:=by rw[←mul_sum,sum_add_distrib,mass,mass];ring
 let col:=fun b=>∑i,w i b
 have I6s:(∑b∈D,col b)=N:=by
  unfold col
  rw[sum_comm]
  simp[mass]
 have cs:=Finset.sum_mul_sq_le_sq_mul_sq D (fun _=>(1:ℝ)) col
 have dc:D.card=13:=by simp[D]
 simp only[one_mul,one_pow,sum_const,dc,nsmul_eq_mul,mul_one,I6s] at cs
 norm_num at cs
 have sw:(∑b∈D,col b^2)=∑i,∑j,∑b∈D,w i b*w j b:=by
  unfold col
  simp only[pow_two,sum_mul,mul_sum]
  rw[sum_comm]
  exact sum_congr rfl fun i _=>by
   rw[sum_comm]
   exact sum_congr rfl fun j _=>sum_congr rfl fun b _=>mul_comm _ _
 rw[sw] at cs
 have key:=sum_le_sum (s:=univ) fun i _=>sum_le_sum (s:=univ) fun j _=>KX i j
 simp only[←mul_sum] at key
 field_simp
 linarith only[mul_le_mul_of_nonneg_left cs h.le,key]
end ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
open scoped Classical BigOperators
open Finset Polynomial
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] {J:Type} [DecidableEq J]
private theorem peel {m n:ℕ} {d p:F[X]} (lo:¬X^(m+1)∣d) (h:X^(m+n)∣d*p):X^n∣p:=by
 by_cases pn:p=0
 ·simp[pn]
 have dn:d≠0:=fun e=>lo (by simp[e])
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff dn] at lo
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff (mul_ne_zero dn pn),rootMultiplicity_mul (mul_ne_zero dn pn)] at h
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff pn]
 omega
/--Remove a jJ of maximal incident sum. The remaining divisibility
requirements AwS IeO by exactly the cost of the removed factor. -/
private theorem sample (f:F[X][X]) (m:ℕ) (y:J→F[X]) (d:J→J→ℕ)
 (base:∀j,X^m∣y j) (s:Finset J)
 (sep:∀i∈s,∀j∈s,i≠j→¬ X^(m+d i j+1)∣y i-y j)
 (KX:∀i∈s,X^(s.card*m+∑j∈s.erase i,d i j)∣f.eval (y i)):
 X^(s.card*m)∣f.eval 0:=by
 induction s using Finset.strongInductionOn generalizing f with
 | _ s ih=>
  rcases s.eq_empty_or_nonempty with rfl|ne
  ·simp
  obtain ⟨a,ha,Qm⟩:=Finset.exists_max_image s (fun i=>∑j∈s.erase i,d i j) ne
  obtain ⟨g,eq⟩:=X_sub_C_dvd_sub_C_eval (p:=f) (a:=y a)
  have id(b:F[X]):f.eval b-f.eval (y a)=(b-y a)*g.eval b:=by
   simpa only[eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval b) eq
  have size:s.card*m=m+(s.erase a).card*m:=by
   rw[add_comm m,←Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one ha]
  have hg:X^((s.erase a).card*m)∣g.eval 0:=by
   apply ih _ (erase_ssubset ha) g (fun i hi j hj=>sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
   intro i hi
   obtain ⟨dif,im⟩:=mem_erase.mp hi
   have bb:=Qm i im
   have d0:=dvd_sub (KX i im) ((pow_dvd_pow _ (Nat.add_le_add_left bb _)).trans (KX a ha))
   rw[id] at d0
   have e:a∈s.erase i:=mem_erase.mpr ⟨dif.symm,ha⟩
   have ds:=sum_erase_add (s.erase i) (d i) e
   rw[erase_right_comm] at ds
   apply peel (sep i im a ha dif)
   rw[show m+d i a+((s.erase a).card*m+∑j∈(s.erase a).erase i,d i j)=
     s.card*m+∑j∈s.erase i,d i j by omega]
   exact d0
  have good:X^(s.card*m)∣f.eval (y a):=
   (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (KX a ha)
  apply (dvd_sub_left good).mp
  rw[id,size,pow_add]
  exact mul_dvd_mul (dvd_sub (dvd_zero _) (base a)) hg
private def K2 (B:F[X][X]) (e:ℕ):F[X][X]:=
 ∑k∈Finset.range (e+1),C (B.coeff k)*X^(e-k)
private theorem K7 (B:F[X][X]) (e:ℕ):(K2 B e).eval 0=B.coeff e:=by
 rw[K2,Finset.sum_range_succ,eval_add,eval_finsetSum,Finset.sum_eq_zero,zero_add,
  Nat.sub_self,pow_zero,mul_one,eval_C]
 intro k hk
 simp only[eval_mul,eval_C,eval_pow,eval_X,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne',mul_zero]

private theorem JpL {u v:F[X]} (B:F[X][X]) (m e L:ℕ)
 (nu:u.eval 0≠0) (dv:X^m∣v) (h:X^(L)∣form B e u v):
 ∃y:F[X],X^m∣y∧X^(L)∣(K2 B e).eval y∧X^(m+L)∣v-u*y:=by
 have cp:IsCoprime (X:F[X]) u:=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nu)
 obtain ⟨a,w,eq⟩:=cp.pow_left (m:=L)
 have d:X^(L)∣1-u*w:=⟨a,by linear_combination -eq⟩
 refine ⟨v*w,dvd_mul_of_dvd_left dv _,?_,?_⟩
 ·have dk (k:ℕ):X^(L)∣1-(u*w)^k:=by
   induction k with
   | zero=>simp
   | succ k ih=>
    rw[show 1-(u*w)^(k+1)=1-u*w+u*w*(1-(u*w)^k) by ring]
    exact dvd_add d (dvd_mul_of_dvd_right ih _)
  apply (dvd_sub_left (dvd_mul_of_dvd_left h (w^e))).mp
  rw[K2,eval_finsetSum,form,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk=>?_
  have a:k≤e:=by simpa using Finset.mem_range.mp hk
  rw[eval_mul,eval_C,eval_pow,eval_X,
   show B.coeff k*(v*w)^(e-k)-B.coeff k*u^k*v^(e-k)*w^e=
    (B.coeff k*(v*w)^(e-k))*(1-(u*w)^k) by
     conv_lhs=>rhs;rhs;rw[←Nat.sub_add_cancel a,pow_add]
     rw[mul_pow,mul_pow];ring]
  exact dvd_mul_of_dvd_right (dk k) _
 ·rw[show v-u*(v*w)=v*(1-u*w) by ring]
  rw[pow_add];exact mul_dvd_mul dv d

private theorem K5 {m:ℕ} {u v s t a b:F[X]}
 (ia:X^(m)∣v-u*a) (ib:X^(m)∣t-s*b) (co:X^(m)∣b-a):X^(m)∣u*t-v*s:=by
 rw[show u*t-v*s=u*(t-s*b)-s*(v-u*a)+(u*s)*(b-a) by ring]
 exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ib _) (dvd_mul_of_dvd_right ia _))
  (dvd_mul_of_dvd_right co _)
variable {I:Type} [Fintype I]
theorem LJ7 (B:F[X][X]) (U V:I→F[X]) (M:I→ℕ) (m e L:ℕ) (ht:L≤14*m)
 (pos:0<Fintype.card I) (Kw:∀i,m+L≤M i)
 (nu:∀i,(U i).eval 0≠0) (dv:∀i,X^m∣V i)
 (val:∀i,X^(L)∣form B e (U i) (V i))
 (kl:∀i j,(m:ℝ)≤kernel U V M i j) (nz:B.coeff e≠0):
  (L:ℝ)≤rootMultiplicity 0 (B.coeff e)+
   26*((1/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel U V M i j)-m):=by
 classical
 let N:ℝ:=Fintype.card I
 have np:0<N:=by unfold N;exact_mod_cast pos
 let c:=fun i j=>U i*V j-V i*U j
 let q:=fun i j=>if c i j=0 then min (M i) (M j)
  else min (min (M i) (M j)) (rootMultiplicity 0 (c i j))
 have qeq (i j:I):(q i j:ℝ)=kernel U V M i j:=by
  simp only[q,c,kernel];split<;>rfl
 have qs (i j:I):q i j=q j i:=by
  have e:c i j= -c j i:=by unfold c;ring
  unfold q;rw[e,min_comm (M i) (M j)];simp only[neg_eq_zero]
  split
  ·rfl
  rename_i ht
  have w:rootMultiplicity 0 (-c j i)=rootMultiplicity 0 (c j i):=by
   apply le_antisymm
   ·rw[le_rootMultiplicity_iff ht,←dvd_neg]
    exact pow_rootMultiplicity_dvd _ _
   rw[le_rootMultiplicity_iff (neg_ne_zero.mpr ht),dvd_neg]
   exact pow_rootMultiplicity_dvd _ _
  rw[w]
 have qlo (i j:I):m≤q i j:=by
  have e:=kl i j
  rw[←qeq] at e
  exact_mod_cast e
 let d:=fun i j=>q i j-m
 have de(i j:I):(d i j:ℝ)=kernel U V M i j-m:=by
  rw[←qeq,←Nat.cast_sub (qlo i j)]
 have nn (i j:I):0≤(d i j:ℝ):=by positivity
 have qchar (i j:I) (w:ℕ):w≤q i j↔w≤M i∧w≤M j∧X^w∣c i j:=by
  unfold q
  split
  ·rename_i h
   simp[h]
  rename_i h
  rw[le_min_iff,le_min_iff,le_rootMultiplicity_iff h,C_0,sub_zero,and_assoc]
 have tree (i j l:I):min (q i l) (q j l)≤q i j:=by
  let w:=min (q i l) (q j l)
  obtain ⟨ui,_,di⟩:=(qchar i l w).mp (min_le_left _ _)
  obtain ⟨uj,_,dj⟩:=(qchar j l w).mp (min_le_right _ _)
  refine (qchar i j w).mpr ⟨ui,uj,?_⟩
  have cp:IsCoprime (X:F[X]) (U l):=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nu l)
  apply cp.pow_left.dvd_of_dvd_mul_left
  rw[show U l*c i j=U j*c i l-U i*c j l by unfold c;ring]
  exact dvd_sub (dvd_mul_of_dvd_right di _) (dvd_mul_of_dvd_right dj _)
 have tri (i j l:I):min (d i l:ℝ) (d j l:ℝ)≤(d i j:ℝ):=by
  exact_mod_cast (show min (d i l) (d j l)≤d i j by unfold d;have:=tree i j l;omega)
 obtain ⟨x,good⟩:=select pos (fun i j=>(d i j:ℝ)) (by intros i j;unfold d;rw[qs]) nn tri
 have K6:(∑i,∑j,(d i j:ℝ))=(∑i,∑j,kernel U V M i j)-N*N*m:=by
  simp only[de,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,N,mul_assoc]
 let r:=rootMultiplicity 0 (B.coeff e)
 by_contra! low
 have bound (a:Fin 14):r+(∑b∈univ.erase a,d (x a) (x b))<L:=by
  have h:=good a
  rw[K6] at h
  rw[show 26*(1/N)^2*((∑i,∑j,kernel U V M i j)-N*N*m)=
    26*((1/N)^2*(∑i,∑j,kernel U V M i j)-m) by field_simp] at h
  exact_mod_cast (lt_of_le_of_lt (add_le_add le_rfl h) low)
 let E:=14*m-(r+1)
 have er:E+r+1=14*m:=by have:=bound 0;omega
 choose y base UZ eq using fun i=>JpL B m e L (nu i) (dv i) (val i)
 let D:=fun a b=>d (x a) (x b)
 have sep (a b:Fin 14) (ab:a≠b):¬X^(m+D a b+1)∣y (x a)-y (x b):=by
  intro oY
  have h1:D a b≤∑j∈univ.erase a,d (x a) (x j):=by
   exact single_le_sum (f:=fun j=>d (x a) (x j)) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨ab.symm,mem_univ _⟩)
  have h2:m+D a b+1≤m+L:=by have:=bound a;omega
  have h3:X^(m+D a b+1)∣c (x b) (x a):=
   K5 ((pow_dvd_pow _ h2).trans (eq (x b))) ((pow_dvd_pow _ h2).trans (eq (x a))) oY
  have h4:m+D a b+1≤min (M (x b)) (M (x a)):=le_min (h2.trans (Kw _)) (h2.trans (Kw _))
  have h5:m+D a b+1≤q (x b) (x a):=by
   unfold q
   split
   ·exact h4
   rename_i hn
   refine le_min h4 ?_
   rw[le_rootMultiplicity_iff hn,C_0,sub_zero];exact h3
  rw[qs] at h5
  unfold D d at h5
  omega
 have full:X^(14*m)∣(C (X^E)*K2 B e).eval 0:=by
  have eq:14*m=(univ:Finset (Fin 14)).card*m:=by simp
  rw[eq]
  apply sample _ _ (fun a=>y (x a)) D (fun a=>base _) _ (fun a _ b _=>sep a b)
  intro a _
  apply (pow_dvd_pow _ (show (univ:Finset (Fin 14)).card*m+(∑j∈univ.erase a,D a j)≤E+L by
    rw[←eq];unfold D;have:=bound a;omega)).trans
  rw[eval_mul,eval_C,pow_add]
  exact mul_dvd_mul (dvd_refl _) (UZ _)
 rw[eval_mul,eval_C,K7,←er,add_assoc,pow_add] at full
 have K4:X^(r+1)∣B.coeff e:=(mul_dvd_mul_iff_left (pow_ne_zero E X_ne_zero)).mp full
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff nz] at K4
 exact Nat.not_succ_le_self r K4
end ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
end
end ProofsTopFour72

section ProofsFlexRebate60
section UnitFlexShared60
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Bx0
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem Rjh [Fintype I] [Infinite L] {z:ℝ} (pos:0<Fintype.card I)
  (ze:z=uzk e) (lo:13≤e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0<v→B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=AzB a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤(if e=13 then 1/50 else 31/2)*(c:ℝ)+(if e=13 then 801/100 else 19)*t:=by
  exact Rje pos (.inr ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end Bx0
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem IFF [Fintype I] [Infinite L] {z:ℝ}
  (pos:0<Fintype.card I) (ze:z=uzk e)
  (lo:13≤e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
   X^(2*A51 T x)*form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣AHN w H h x∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
   CW7 w H J e h B x-3*(z/n)^2*(∑i,∑j,BXL w G H g h P Q p x i j)
    ≤(if e=13 then 1/50 else 31/2)*(c:ℝ)+(if e=13 then 801/100 else 19)*A51 T x:=by
  have n:=CWb f.Dnw.gn w H x
  obtain ⟨c,u,v,pr⟩:=CQ8 n.1
  have bd:(AHN w J B x).natDegree≤e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold AhP at raw
  rw[v] at fn raw
  unfold BXL AhP CW7
  rw[pe,v]
  have KX:=Bx0.Rjh (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=AHN w J B x) (v:=Ayc w G g x) (t:=A51 T x) pos ze lo hi hd bd rn pr (f.EXl x)
   (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x) fn raw
  exact KX
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
section
theorem Fop (e:ℕ) (lo:13≤e) (hi:e≤15) (n v j u a k q c t:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (te:a=n*(4*j+u)) (ke:n*n*j≤k)
  (MO:6*(uzk e/n)*a+v-q-3*(uzk e/n)^2*k≤(if e=13 then 1/50 else 31/2)*c+(if e=13 then 801/100 else 19)*t):
  6*(ueJ e/n)*a+v-q-3*(ueJ e/n)^2*k≤
    (if e=13 then 1/50 else 31/2)*c+(if e=13 then 801/100 else 19)*t+(if e=13 then 861/50 else if e=14 then 14 else 12)*u-(if e=13 then 2763/100 else 44)*j:=by
  rw[te] at MO ⊢
  have p:=mul_nonneg (sq_nonneg n) jj
  have pu:=mul_nonneg (sq_nonneg n) uu
  interval_cases e<;>norm_num[ueJ,uzk] at MO ⊢<;>field_simp at MO ⊢<;>linarith only[p,pu,ke,MO]
end
section
open Polynomial ubi ucD uco.Grove
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2] {I:Type}
theorem M2J {r:L[X]} (rn:r≠0) (x:L) (n:ℕ):
  rootMultiplicity x (r^n)=n*rootMultiplicity x r:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n rn) rn),ih,Nat.succ_mul]
theorem Jtb {r U f XP M:L[X]} (x:L) (rx:r.eval x=0)
  (cp:IsCoprime r XP) (cm:IsCoprime r M) (fn:f≠0) (eq:XP^4*f=r^4*U*M):
  rootMultiplicity x f=4*rootMultiplicity x r+rootMultiplicity x U:=by
  have ok (A:L[X]) (p:IsCoprime r A):A.eval x≠0:=by
    obtain ⟨a,b,e⟩:=p
    intro h
    have c:=congrArg (eval x) e
    simp only[eval_add,eval_mul,rx,h,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have cn:XP≠0:=fun h=>ok XP cp (by rw[h,eval_zero])
  have k:=mul_ne_zero (pow_ne_zero 4 cn) fn
  have lr:=k
  rw[eq] at k
  have rr:=left_ne_zero_of_mul k
  have rn:r≠0:=fun h=>left_ne_zero_of_mul rr (by rw[h];norm_num)
  have b:=congrArg (rootMultiplicity x) eq
  rw[rootMultiplicity_mul lr,rootMultiplicity_mul k,rootMultiplicity_mul rr,M2J rn,
   M2J cn,rootMultiplicity_eq_zero (show ¬XP.IsRoot x from ok XP cp),
   rootMultiplicity_eq_zero (show ¬M.IsRoot x from ok M cm)] at b
  omega
theorem H9Q {r:L[X]} (P Q:I→ L[X]) (M:I→ℕ) (w:ℕ) (x:L)
  (mh:∀i,rootMultiplicity x r≤M i)
  (div:∀i j,r∣P i*Q j-Q i*P j) (i j:I):
  (rootMultiplicity x r:ℝ)≤kernel (up w P Q (some x)) (dn Q (some x)) M i j:=by
  have m:=le_min (mh i) (mh j)
  let V:=P i*Q j-Q i*P j
  have ee:up w P Q (some x) i*dn Q (some x) j-dn Q (some x) i*up w P Q (some x) j=
    uni 0 V (some x):=by
   change AHX x (P i)*AHX x (Q j)-AHX x (Q i)*AHX x (P j)=AHX x (P i*Q j-Q i*P j)
   rw[map_sub,map_mul,map_mul]
  rw[kernel,ee]
  split
  ·exact Nat.cast_le.mpr m
  rename_i ne
  have vn:V≠0:=fun e=>ne (by rw[e,uni,map_zero])
  rw[EGo vn]
  exact Nat.cast_le.mpr (le_min m ((le_rootMultiplicity_iff vn).mpr
   ((pow_rootMultiplicity_dvd r x).trans (div i j))))
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
open ugW
variable {ℓ:ℕ} (sd:CiQ D T r U ℓ t.P t.Q)
include sd
theorem FH4 (x:L) (rx:(μ r).eval x=0):¬∃i,jJ i=x:=by
  rintro ⟨i,rfl⟩
  change (r.map ι).eval _=0 at rx
  rw[jJ,eval_map_apply] at rx
  exact usH sd.rc i ((_root_.map_eq_zero_iff ι (ι).injective).mp rx)
theorem ugd (x:L) (rx:(μ r).eval x=0) (i:↥t.ABT):
  AhP W₀ H₀ 4 h₀ t.P t.Q (some x) i=4*AAz(x,r)+AAz(x,U):=by
  rw[AhP,up,dn,B87 _ t.frame.hc (t.frame.Auc.pd i),EGo (t.frame.fn i)]
  obtain ⟨XP,M,cp,cm,eq⟩:=sd.val i
  exact Jtb x rx cp cm (t.frame.fn i) eq
theorem AK1:
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),AAz(x,r))=r.natDegree:=by
  have inc:(μ r).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have rx:(μ r).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   have non:0<t.ABT.card:=lt_of_lt_of_le (by decide:0<70000000) t.n
   obtain ⟨y,hy⟩:=Finset.card_pos.mp non
   let i:↥t.ABT:=⟨y,hy⟩
   refine Finset.mem_filter.mpr ⟨t.ih i (Multiset.mem_toFinset.mpr ((mem_roots (t.frame.fn i)).mpr ?_)),?_⟩
   ·obtain ⟨XP,M,cp,cm,eq⟩:=sd.val i
    have h:=congrArg (eval x) eq
    rw[eval_mul,eval_pow,eval_mul,eval_mul,eval_pow,rx] at h
    have k:XP.eval x≠0:=by
     obtain ⟨a,b,u⟩:=cp
     intro v
     have c:=congrArg (eval x) u
     simp only[eval_add,eval_mul,rx,v,mul_zero,add_zero,eval_one,zero_ne_one] at c
    change eval x _=0
    simpa only [zero_pow (by decide:4≠0),zero_mul,mul_eq_zero,or_iff_right (pow_ne_zero 4 k)] using h
   rw[token,EGn D (t.FH4 sd x rx)];omega
  have z:=GW3 _ (μ r) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexShared60

section UnitFlexRebate60
section EarlierProof
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I] [Infinite L]
variable {P Q:I→ L[X]} {M:I→ℕ} {B:L[X][X]}
/--The oA and the degree bound control the oY sum of contacts. -/
theorem Rpn (n j u c v K R:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:c≤u) (uj:u≤j) (det:n*n*j≤K) (vol:v=0)
  (MO:6*(4/n)*(n*(4*j+u))+20/3*v-R-3*(4/n)^2*K≤0*c+28/3*0):
  6*(ueJ 14/n)*(n*(4*j+u))+uhc 14*v-R-3*(ueJ 14/n)^2*K≤
   31*u-6585/100*j:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at MO ⊢
  norm_num[ueJ,uhc] at MO k vol ⊢
  linarith only[vol,k,MO,jj,uu,cu,uj]

/--On the Px divisor the DJk order is exactly Bms its
multiplicity.  The residual AV0 still forces a negative contribution. -/
theorem Rpp (n j u c v K R qcost ADK:ℝ) (nl:0≤ADK) (tr:2199/500*min (10*j+3*u+2*v) (14*j)≤ADK+115*((1/n)^2*K-j)) (vv:0≤v) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:3*c≤3*j+qcost) (nn:0≤qcost) (uj:u≤j) (det:n*n*j≤K) (vol:v=0∨10*j+3*u+2*v≤14*(1/n)^2*K)
  (MO:6*((14/3)/n)*(n*(4*j+u))+28/3*v-R-3*((14/3)/n)^2*K≤2*c+28/3*j):
  6*(ueJ 14/n)*(n*(4*j+u))+uhc 14*v-R-3*(ueJ 14/n)^2*K≤
   (-496/5)*j+2*c+13*u+(27/5)*qcost+ADK:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at MO ⊢
  norm_num[ueJ,uhc] at MO k vol ⊢
  rw[mul_min_of_nonneg _ _ (by norm_num:(0:ℝ)≤2199/500),min_le_iff] at tr
  norm_num at tr
  rcases vol with h|h<;>rcases tr with tr|tr<;>linarith only[h,k,MO,jj,uu,cu,nn,uj,nl,tr,vv]

namespace Frame
variable {w G H J e:ℕ} {g h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem LX0 (pos:0<Fintype.card I) (he:e=14)
  (x:Option L) (j Kc:ℕ) (zero:Ayc w G g x=0)
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
    form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,AhP w H 4 h P Q x i=4*j+Kc)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,BXL w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣AHN w H h x∧
  (c≤Kc→Kc≤j→
   let n:ℝ:=Fintype.card I
   6*(ueJ e/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
    CW7 w H J e h B x-3*(ueJ e/n)^2*(∑i,∑l,BXL w G H g h P Q p x i l)
      ≤31*Kc-6585/100*j):=by
  subst e
  have n:=CWb f.Dnw.gn w H x
  obtain ⟨c,u,v,pr⟩:=CQ8 n.1
  have bd:(AHN w J B x).natDegree≤14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro cu uj N
  have sum:(∑i,(AhP w H 4 h P Q x i:ℝ))=N*(4*j+Kc):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine Rpn N j Kc c _ _ _ (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) (by exact_mod_cast cu) (by exact_mod_cast uj) ke ?_ ?_
  ·exact_mod_cast zero
  rw[←sum]
  rw[v] at hd rn
  unfold AhP at raw
  rw[v] at fn raw
  unfold BXL AhP CW7
  rw[pe,v]
  have KX:=Bx0.Mt2 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=AHN w J B x)
   (v:=Ayc w G g x) (t:=0) (e:=14) (bound:=0) (z:=4) (rate:=20/3)
   pos ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩ (by decide) (by decide) hd bd rn pr (f.EXl x)
   (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x) fn (by simpa using raw)
  simpa only[N,Nat.cast_zero,if_neg (by decide:¬(14:ℕ)=13)] using KX
include f in
theorem M7a (pos:0<Fintype.card I) (he:e=14)
  (x:Option L) (j Kc:ℕ)
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
    X^(2*j)*form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,AhP w H 4 h P Q x i=4*j+Kc)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,BXL w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣AHN w H h x∧
  (∀qcost:ℝ,0≤qcost→3*(c:ℝ)≤3*j+qcost→Kc≤j→
   ∀ADK:ℝ,0≤ADK→
   let n:ℝ:=Fintype.card I
   (2199/500*min (10*(j:ℝ)+3*Kc+2*Ayc w G g x) (14*j)≤ADK+115*((1/n)^2*(∑i,∑l,BXL w G H g h P Q p x i l)-j))→
   6*(ueJ e/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
    CW7 w H J e h B x-3*(ueJ e/n)^2*(∑i,∑l,BXL w G H g h P Q p x i l)
      ≤(-496/5)*j+2*c+13*Kc+(27/5)*qcost+ADK):=by
  subst e
  have n:=CWb f.Dnw.gn w H x
  obtain ⟨c,u,v,pr⟩:=CQ8 n.1
  have bd:(AHN w J B x).natDegree≤14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro qcost nn cu uj ADK nl N alt
  have sum:(∑i,(AhP w H 4 h P Q x i:ℝ))=N*(4*j+Kc):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine Rpp N j Kc c _ _ _ qcost ADK nl alt (Nat.cast_nonneg (Ayc w G g x)) (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) cu nn (by exact_mod_cast uj) ke ?_ ?_
  ·by_cases zero:Ayc w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have K8:=f.EXl x (Nat.pos_of_ne_zero zero)
   unfold BXL
   rw[pe]
   have d:=Mv7 (P:=up w P Q x) (Q:=dn Q x)
     (M:=AzB (AhP w H 4 h P Q x) (fun _=>0) (Ayc w G g x))
     pos bd K8 (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x)
     (10*j+3*Kc+2*Ayc w G g x)
     (fun i=>by rw[AzB,val];omega)
     (fun i=>by
       have h0:=raw i
       rw[val,show 3*(4*j+Kc)+2*Ayc w G g x=2*j+(10*j+3*Kc+2*Ayc w G g x) by omega,
         pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h0
       exact h0)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold AhP at raw
  rw[v] at fn raw
  unfold BXL AhP CW7
  rw[pe,v]
  have KX:=Bx0.Mt2 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=AHN w J B x)
   (v:=Ayc w G g x) (t:=j) (e:=14) (bound:=2) (z:=14/3) (rate:=28/3)
   pos ⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩ (by decide) (by decide) hd bd rn pr (f.EXl x)
   (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x) fn (by simpa using raw)
  simpa only[N,if_neg (by decide:¬(14:ℕ)=13)] using KX
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
open ugW
variable {ℓ:ℕ} (sd:CiQ D T r U ℓ t.P t.Q)
include NL sd in
theorem IEj (rn:r≠0) (rt:IsCoprime r T) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (rx:(μ r).eval x=0):
  t.BMM (some x)≤(if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+(if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*AAz(x,r):=by
  have off:=t.FH4 sd x rx
  have tx:token D (some x)=0:=by rw[token,EGn D off]
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,Axz,u7v D T off,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.IFF n rfl t.PI.low t.PI.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:c≤AAz(x,U):=GZF aux x div (by rw[BPA];exact rx)
  let N:ℝ:=Fintype.card (↥t.ABT)
  let a':=AhP W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=BXL W₀ t.PI.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*AAz(x,r)+AAz(x,U)):=by
   simp only[a',t.ugd sd x rx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.ABT):(AAz(x,r):ℝ)≤k i j:=by
   apply H9Q t.P t.Q _ W₀ x _ sd.det
   intro l
   rw[AzB,t.ugd sd x rx l]
   omega
  have ke:N*N*AAz(x,r)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  have tz:AAz(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    have g:=IsCoprime.map rt μ
    obtain ⟨i,j,h⟩:=g
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx,mul_zero] at f
    exact zero_ne_one f
  by_cases he:t.PI.e=14
  ·have K3:A51 (μ T) (some x)=0:=tz
   by_cases vp:0<Ayc W₀ t.PI.G a (some x)
   ·have jp:0<AAz(x,r):=(rootMultiplicity_pos (Polynomial.map_ne_zero rn)).mpr rx
    have un(i:↥t.ABT):(dn t.Q (some x) i).eval 0≠0:=by
     change (taylor x (t.Q i)).eval 0≠0
     rw[taylor_eval,zero_add]
     obtain ⟨z,w,e⟩:=sd.WU i
     intro h
     have eq:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,h,mul_zero,zero_add,eval_one] at eq
     exact zero_ne_one eq
    have det(i l:↥t.ABT):X^AAz(x,r)∣up W₀ t.P t.Q (some x) i*dn t.Q (some x) l-
       dn t.Q (some x) i*up W₀ t.P t.Q (some x) l:=by
     change X^AAz(x,r)∣AHX x (t.P i)*AHX x (t.Q l)-AHX x (t.Q i)*AHX x (t.P l)
     rw[←map_mul,←map_mul,←map_sub]
     have z:=_root_.map_dvd (AHX x) ((pow_rootMultiplicity_dvd (μ r) x).trans (sd.det i l))
     rw[map_pow,map_sub,show AHX x X=X+C x by exact taylor_X x,show AHX x (C x)=C x by exact taylor_C x x,add_sub_cancel_right] at z
     exact z
    have bound:=t.frame.LX1 (f:=D.f0.map μ) NL n he x (AAz(x,r)) (AAz(x,U)) jp vp p px
      (t.ugd sd x rx) kl un det (t.Eaf he) t.ct.fc t.eq
    unfold BMM
    apply sub_le_iff_le_add.mpr
    unfold uk6
    simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
     Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
    simp only[BXL,px] at bound
    rw[tz,Nat.cast_zero,mul_zero,add_zero]
    simp [he] at bound ⊢
    exact bound
   obtain ⟨c',dv,rate⟩:=t.frame.LX0 n he (some x) (AAz(x,r)) (AAz(x,U))
    (by omega) (by simpa only[K3,mul_zero,pow_zero,one_mul] using t.raw NL (some x)) p px
    (t.ugd sd x rx) ke
   have xu:AAz(x,U)≤AAz(x,r):=
    (le_rootMultiplicity_iff (Polynomial.map_ne_zero rn)).mpr
      ((pow_rootMultiplicity_dvd (μ U) x).trans (map_dvd μ sd.IFS))
   have bound:=rate (GZF aux x dv (by rw[BPA];exact rx)) xu
   apply (t.u7b _).trans
   unfold uk6
   simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[BXL,px] at bound
   rw[tz,Nat.cast_zero,mul_zero,add_zero]
   simp [he] at bound ⊢
   exact bound
  apply (t.u7b _).trans
  simp only [if_neg he]
  have KX:=Fop t.PI.e t.PI.low t.PI.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke MO
  have e:(if t.PI.e=13 then 1/50 else 31/2)*(c:ℝ)+(if t.PI.e=13 then 801/100 else 19)*A51 (μ T) (some x)+
    (if t.PI.e=13 then 861/50 else if t.PI.e=14 then 14 else 12)*AAz(x,U)-(if t.PI.e=13 then 2763/100 else 44)*AAz(x,r)≤
    (if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+(if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)-(if t.PI.e=13 then 429/16 else 40)*AAz(x,r):=by
   rw[show A51 (μ T) (some x)=AAz(x,T) from rfl]
   have hc:(c:ℝ)≤AAz(x,U):=by exact_mod_cast ch
   have hu:0≤(AAz(x,U):ℝ):=Nat.cast_nonneg _
   have ht:0≤(AAz(x,T):ℝ):=Nat.cast_nonneg _
   rw[tz,Nat.cast_zero]
   split_ifs<;>linarith only[hc,hu,Nat.cast_nonneg (α:=ℝ) (AAz(x,r))]
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,BXL,px] at KX
  simp only [if_neg he] at e KX
  exact KX.trans e
include NL sd in
theorem O5G (rn:r≠0) (rt:IsCoprime r T) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (rx:(μ r).eval x=0):
  t.BMM (some x)≤(if t.PI.e=13 then 431/25 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+(if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)-(if t.PI.e=13 then 2763/100 else if t.PI.e=14 then 6585/100 else 40)*AAz(x,r):=by
  have off:=t.FH4 sd x rx
  have tx:token D (some x)=0:=by rw[token,EGn D off]
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,Axz,u7v D T off,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.IFF n rfl t.PI.low t.PI.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:c≤AAz(x,U):=GZF aux x div (by rw[BPA];exact rx)
  let N:ℝ:=Fintype.card (↥t.ABT)
  let a':=AhP W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=BXL W₀ t.PI.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*AAz(x,r)+AAz(x,U)):=by
   simp only[a',t.ugd sd x rx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.ABT):(AAz(x,r):ℝ)≤k i j:=by
   apply H9Q t.P t.Q _ W₀ x _ sd.det
   intro l
   rw[AzB,t.ugd sd x rx l]
   omega
  have ke:N*N*AAz(x,r)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  have tz:AAz(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    have g:=IsCoprime.map rt μ
    obtain ⟨i,j,h⟩:=g
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx,mul_zero] at f
    exact zero_ne_one f
  by_cases he:t.PI.e=14
  ·have K3:A51 (μ T) (some x)=0:=tz
   by_cases vp:0<Ayc W₀ t.PI.G a (some x)
   ·have jp:0<AAz(x,r):=(rootMultiplicity_pos (Polynomial.map_ne_zero rn)).mpr rx
    have un(i:↥t.ABT):(dn t.Q (some x) i).eval 0≠0:=by
     change (taylor x (t.Q i)).eval 0≠0
     rw[taylor_eval,zero_add]
     obtain ⟨z,w,e⟩:=sd.WU i
     intro h
     have eq:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,h,mul_zero,zero_add,eval_one] at eq
     exact zero_ne_one eq
    have det(i l:↥t.ABT):X^AAz(x,r)∣up W₀ t.P t.Q (some x) i*dn t.Q (some x) l-
       dn t.Q (some x) i*up W₀ t.P t.Q (some x) l:=by
     change X^AAz(x,r)∣AHX x (t.P i)*AHX x (t.Q l)-AHX x (t.Q i)*AHX x (t.P l)
     rw[←map_mul,←map_mul,←map_sub]
     have z:=_root_.map_dvd (AHX x) ((pow_rootMultiplicity_dvd (μ r) x).trans (sd.det i l))
     rw[map_pow,map_sub,show AHX x X=X+C x by exact taylor_X x,show AHX x (C x)=C x by exact taylor_C x x,add_sub_cancel_right] at z
     exact z
    have bound:=t.frame.LX1 (f:=D.f0.map μ) NL n he x (AAz(x,r)) (AAz(x,U)) jp vp p px
      (t.ugd sd x rx) kl un det (t.Eaf he) t.ct.fc t.eq
    unfold BMM
    apply sub_le_iff_le_add.mpr
    unfold uk6
    simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
     Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
    simp only[BXL,px] at bound
    rw[tz,Nat.cast_zero,mul_zero,add_zero]
    simp [he] at bound ⊢
    exact bound
   obtain ⟨c',dv,rate⟩:=t.frame.LX0 n he (some x) (AAz(x,r)) (AAz(x,U))
    (by omega) (by simpa only[K3,mul_zero,pow_zero,one_mul] using t.raw NL (some x)) p px
    (t.ugd sd x rx) ke
   have xu:AAz(x,U)≤AAz(x,r):=
    (le_rootMultiplicity_iff (Polynomial.map_ne_zero rn)).mpr
      ((pow_rootMultiplicity_dvd (μ U) x).trans (map_dvd μ sd.IFS))
   have bound:=rate (GZF aux x dv (by rw[BPA];exact rx)) xu
   apply (t.u7b _).trans
   unfold uk6
   simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[BXL,px] at bound
   rw[tz,Nat.cast_zero,mul_zero,add_zero]
   simp [he] at bound ⊢
   exact bound
  apply (t.u7b _).trans
  simp only [if_neg he]
  have KX:=Fop t.PI.e t.PI.low t.PI.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke MO
  have e:(if t.PI.e=13 then 1/50 else 31/2)*(c:ℝ)+(if t.PI.e=13 then 801/100 else 19)*A51 (μ T) (some x)+
    (if t.PI.e=13 then 861/50 else if t.PI.e=14 then 14 else 12)*AAz(x,U)-(if t.PI.e=13 then 2763/100 else 44)*AAz(x,r)≤
    (if t.PI.e=13 then 431/25 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+(if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)-(if t.PI.e=13 then 2763/100 else 40)*AAz(x,r):=by
   rw[show A51 (μ T) (some x)=AAz(x,T) from rfl]
   have hc:(c:ℝ)≤AAz(x,U):=by exact_mod_cast ch
   have hu:0≤(AAz(x,U):ℝ):=Nat.cast_nonneg _
   have ht:0≤(AAz(x,T):ℝ):=Nat.cast_nonneg _
   rw[tz,Nat.cast_zero]
   split_ifs<;>linarith only[hc,hu,Nat.cast_nonneg (α:=ℝ) (AAz(x,r))]
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,BXL,px] at KX
  simp only [if_neg he] at e KX
  exact KX.trans e
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexRebate60
end ProofsFlexRebate60
