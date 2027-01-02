import ProximityPrize.SubmissionBinaryLower.UnitChain72
import ProximityPrize.SubmissionBinaryLower.CashKernel70
set_option Elab.async false
set_option linter.all false
section ProofsUnitRate72
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF

theorem fJJ (D:kA) (c:ℕ) (sm:c≤D.n0) :
 (0:ℤ)≤ME.UM.aLD D 1 1 1 0 c 8 ∧
 ME.UM.aLD D 1 1 1 0 D.n0 8≤
 ME.UM.aLD D 1 1 1 0 c 8+190381*((D.n0:ℤ)-c):=by
 unfold ME.UM.aLD
 simp only[false_and,
   and_false,
   true_and,
   and_true,
   Int.reduceEq,
   ME.UM.btB,
   ME.UM.bGv,
   ME.UM.bGw,
   if_true,
   if_false,
   if_neg (show ¬((8:ℤ)=11 ∧ 42000<ME.UM.jR D) by omega),
   if_neg (by decide:¬((8:ℤ)=8 ∧ (8:ℤ)=19)),
   if_pos (by decide:(8:ℤ)=8),
   if_neg (by decide:¬((8:ℤ)=8 ∧ (11:ℤ)=19)),
   if_neg (by decide:(11:ℤ)≠8),
   if_pos (by decide:(11:ℤ)=11),
   if_pos (by decide:((8:ℤ)=8 ∧ (19:ℤ)=19)),
   if_neg (by decide:(19:ℤ)≠8),
   if_neg (by decide:(19:ℤ)≠11),
   if_neg (by decide:(19:ℤ)≠22),
   if_neg (by decide:(19:ℤ)≠26),
   if_neg (by decide:(19:ℤ)≠31),
   if_pos (by decide:(19:ℤ)=19)]
 omega
noncomputable def uwb (D:kA):ℤ:=
 347492028000-1100000*((D.W_F:ℤ)-5242874)-20000*(aK8 D 1 1 1:ℤ)-
  1433000*D.n0-1403000*D.n1+1346750*D.n3-ME.UM.aLD D 1 1 1 0 D.n0 8
def fmO (D:kA):Prop:=
 0<uwb D ∧ D.n0+D.n1+D.n3≤16500 ∧
 uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤237000000+90*(aK8 D 1 1 1:ℤ) ∧
 uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤283000000

theorem m09 (l c:ℕ) (ps:fmO D) (sm:c≤D.n0) {B:ℕ}
  (ofr:hEs l c B):
  ∃s:ℤ,ME.UM.eiq D (2*(l+2560)) s (B-7651) ∧
   ME.UM.rate D 1 1 1 0 (l+2560) s c:=by
 obtain ⟨a,r,lr,OT,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=ofr
 obtain ⟨base,ex,p,q⟩:=ps
 have hx:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 have ub: -2735471360+10240*((D.W_F:ℤ)-5242874)+3328*(aK8 D 1 1 1:ℤ)-183040*D.n0-129184*D.n1-26050*D.n3≤
       ME.UM.aLD D 1 1 1 0 D.n0 8:=by
  unfold ME.UM.aLD
  have hz:Df D 1=0:=by simp[Df]
  rw[if_neg (by omega)]
  apply le_max_of_le_right
  unfold ME.UM.btB
  rw[if_pos rfl]
  apply le_max_of_le_left
  apply le_max_of_le_left
  simp [ME.UM.bGv,ME.UM.bGw,hz]
 have wh:=D.hWF_lo
 unfold wY at wh
 have facts: ∃y w:ℤ,ulC (y-a) w B c ∧
    1000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*(l+2560))-2*1478981-1048575)≤
    1000*w+746000+2882*((D.n0:ℤ)+D.n1+D.n3) ∧
    uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤10000*(y-430000):=by
  -- The residual OT controls both the returned aA0 and W_F.
  -- A large OT therefore forces a smaller main diagonal.
  by_cases h0:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤236280000
  ·refine ⟨453628,507592+2*r,b0,?_,h0⟩
   clear * - wh lr base ub
   unfold uwb at base
   unfold TK.H
   omega
  by_cases h1:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤237300000
  ·refine ⟨453730,507379+2*r,b1,?_,h1⟩
   clear * - wh lr p h0 ub
   unfold uwb at p h0
   unfold TK.H
   omega
  by_cases h2:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤237780000
  ·refine ⟨453778,507308+2*r,b2,?_,h2⟩
   clear * - wh lr p h1 ub
   unfold uwb at p h1
   unfold TK.H
   omega
  by_cases h3:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤238450000
  ·refine ⟨453845,507196+2*r,b3,?_,h3⟩
   clear * - wh lr p h2 ub
   unfold uwb at p h2
   unfold TK.H
   omega
  by_cases h4:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤239390000
  ·refine ⟨453939,507039+2*r,b4,?_,h4⟩
   clear * - wh lr p h3 ub
   unfold uwb at p h3
   unfold TK.H
   omega
  by_cases h5:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤240740000
  ·refine ⟨454074,506818+2*r,b5,?_,h5⟩
   clear * - wh lr p h4 ub
   unfold uwb at p h4
   unfold TK.H
   omega
  by_cases h6:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤242730000
  ·refine ⟨454273,506502+2*r,b6,?_,h6⟩
   clear * - wh lr p h5 ub
   unfold uwb at p h5
   unfold TK.H
   omega
  by_cases h7:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤245600000
  ·refine ⟨454560,506036+2*r,b7,?_,h7⟩
   clear * - wh lr p h6 ub
   unfold uwb at p h6
   unfold TK.H
   omega
  by_cases h8:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤249580000
  ·refine ⟨454958,505363+2*r,b8,?_,h8⟩
   clear * - wh lr p h7 ub
   unfold uwb at p h7
   unfold TK.H
   omega
  by_cases h9:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤252490000
  ·refine ⟨455249,504430+2*r,b9,?_,h9⟩
   clear * - wh lr p h8 ub
   unfold uwb at p h8
   unfold TK.H
   omega
  by_cases rR:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤255400000
  ·refine ⟨455540,503754+2*r,b10,?_,rR⟩
   clear * - wh lr p h9 ub
   unfold uwb at p h9
   unfold TK.H
   omega
  by_cases lW:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤259350000
  ·refine ⟨455935,503066+2*r,b11,?_,lW⟩
   clear * - wh lr p rR ub
   unfold uwb at p rR
   unfold TK.H
   omega
  by_cases qG:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤263300000
  ·refine ⟨456330,502148+2*r,b12,?_,qG⟩
   clear * - wh lr p lW ub
   unfold uwb at p lW
   unfold TK.H
   omega
  by_cases DW:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤268150000
  ·refine ⟨456815,501215+2*r,b13,?_,DW⟩
   clear * - wh lr p qG ub
   unfold uwb at p qG
   unfold TK.H
   omega
  by_cases BO:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤273000000
  ·refine ⟨457300,500087+2*r,b14,?_,BO⟩
   clear * - wh lr p DW ub
   unfold uwb at p DW
   unfold TK.H
   omega
  by_cases Gh:uwb D-1200000*max 0 ((D.n0:ℤ)-851)+8000*((D.n0:ℤ)+D.n1+D.n3)≤278000000
  ·refine ⟨457800,498941+2*r,b15,?_,Gh⟩
   clear * - wh lr p BO ub
   unfold uwb at p BO
   unfold TK.H
   omega
  have Cl:=q
  refine ⟨458300,497778+2*r,b16,?_,Cl⟩
  clear * - wh lr p Gh ub
  unfold uwb at p Gh
  unfold TK.H
  omega
 obtain ⟨y,w,ticket,hw,cash⟩:=facts
 obtain ⟨N,hN,s,d,m,e,x,b,p',u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket ((D.n0:ℤ)+D.n1+D.n3) (by clear * - sm;omega) (by clear * - ex;omega)
 unfold ME.UM.eiq ME.UM.jR ME.UM.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=aGG D
  clear * - hN u v
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,b,p',u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - hw u4;omega
 ·clear * - u5;omega
 have dec:=(fJJ D c sm).2
 clear * - cash ka sm OT dec
 unfold uwb at cash
 generalize D.n0=nn81,D.n1=mm81,D.n3=vv81,aK8 D 1 1 1=bb81,D.W_F=ww81 at *
 omega
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end ProofsUnitRate72

section ProofsFlexCuts60
section UnitScalarCash65
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem m07 (t n m v τ tags ℓ o:ℤ)
  (ex81:1000000*t+2460846*n+1230349*m-1146553*v-75293*τ<298224000000)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (aIp:10*v+o≤7*t-2097166+8*(n+m))
  (half:2*ℓ≤n+2) (quarter:4*ℓ≤n+300) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<297493000000)
  (dτ:τ≤ t)
  (low80:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<297683000000)
  (jR:4300000000000+(if 117800≤n+m+v then 110000000000 else 0)≤351792028000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  160000≤t∧t≤380800∧
  5124447629+1500*(7*t-2097166+8*(n+m)-10*v)+41100*v+5100*o+202775*0+277338*0+52022*0+
    354475*0+61622*0+212144*ℓ+212144*0<21453*t+21906*m+78376*0+25106*n∧
  21*(ℓ+0)+8*(0+0)+2*0+4≤141400∧
  21*(ℓ+0)+8*(0+0)+2*0+4+t+4*n+2*m+2*0+4*0+0+0≤492100∧
  7063000+4*n+2*m+2*0+4*0+0+0≤7147142+t∧
  t+2*(4*n+2*m+2*0+4*0+0+0)+4*0+17*0+0≤662814:=by
  split_ifs at jR <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitScalarCash65

section UnitBlendCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem mlU (t n m v τ tags ℓ o:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (aIp:10*v+o≤7*t-2097166+8*(n+m))
  (pl:0≤ℓ) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<297493000000)
  (dτ:τ≤ t)
  (mu78:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (δ:ℤ) (pos:0≤δ) (gl:2*ℓ≤n+δ)
  (jR:4300000000000+1600000000*δ≤351792028000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+300+256*(1048575+0)+256*(0+0-0)+24*t<32*(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))+14400000∧ℓ+0≤1476421∧0≤(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))∧(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))+8*(0+0-0)≤15155000∧
  104*(1048575+0)+24*t+80*(0+0-0)+500≤8*(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))∧
  (4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+200+324*(1048575+0)+360*(0+0-0)<36*(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))+23999900∧
  10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+4000000+3022464*(1048575+0)+2198528*(0+0-0)+240000*t<361600*(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))∧
  2*(10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+4000000+3050724*(1048575+0)+2247048*(0+0-0)+240000*t)<2*(363600*(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963)))+14399*((1048575+0)-3*t-6)∧
  100*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+80000+36321*(1048575+0)+32562*(0+0-0)+2400*t<4020*(2*(4*1048575+t-4*0-0-5*0)+4*1476421-4*ℓ-4*0+(t+ℓ)-(320963))+439*(2*(1048575+0)-3*t-6):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitBlendCuts60

section UnitFlexCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem mlV (t n m v τ tags ℓ δ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<297493000000)
  (dτ:τ≤ t)
  (re:1000000*t+2457319*n+1228544*m-1085106*v-63156*τ+50796*(tags-v)<303721233675)
  (cros:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ+31034*(tags-v)<297478000000)
  (ra78:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(tags-v)<303681920112)
  (sh:1000*t+1278*(2*n+m)≤319555000+1210*v)
  (jS:ℓ=0 ∨ 4*ℓ+t≤320963+2*v)
  (pos:0≤δ) (Di:2*ℓ≤n+δ)
  (gift:ℤ) (gpos:0≤gift) (pad:160*ℓ≤gift+48*n+12000) (actual:160*ℓ≤gift+48*n-40*δ+12000) (hh:160*ℓ≤gift+88*n-80*δ)
  (aux80:1000000*t+2389827*n+1194786*m-1092226*v-75685*τ+33948*(tags-v)<296802022469)
  (jR:((if n+m+v≤7707 ∧ n-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤351792028000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  ((190800*t+75508*n+234008*m+9745*tags+533352*ℓ < 256900*v+10000*τ+58679356308+1437*gift) ∨ (190800*t+65508*n+234008*m+533352*ℓ < 256900*v+255*tags+58679356308+1437*gift)) ∧
  (967590*t+919566*m+7737660*ℓ+(if gift=0 then 0 else 25560*n) <
    2117934*n+1215000*v+310517447922+15930*gift) ∧
  (8393997*t+10986960*m+34312320*ℓ <
    3013040*n+12400000*v+2828953809489):=by
  split_ifs at jR with h
  ·rcases jS with jS|jS <;> refine ⟨?_,?_,?_⟩ <;> first | linarith | (split <;> linarith) | (by_contra! no;linarith)
  have cases:7708≤n+m+v ∨ δ+133≤n:=by omega
  rcases cases with large|many <;> rcases jS with jS|jS <;> refine ⟨?_,?_,?_⟩ <;> first | linarith | (split <;> linarith) | (by_contra! no;linarith)
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexCuts60
end ProofsFlexCuts60

section ProofsCashTotal70
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.KT)):ℝ)
local notation "p₀" => (anH t.P t.Q (target D) (arA D T))
local notation "pZ" => (anH t.P t.Q (target D) (bdU D))
local notation "kt" => (aWY W₀ t.tier.G H₀ a h₀ t.P t.Q p₀)
theorem lNi (he:t.tier.e=13∨t.tier.e=14) (safe:t.dFv):
  let z:ℝ:=UT t.tier.e
  let n:ℝ:=Fintype.card (↥t.KT)
  let p:=anH t.P t.Q (target D) (arA D T)
  let η:ℝ:=ue3 t.tier.e
  let N₀:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*aPq H₀ 4 t.Q+6*(z/n)*η*aHA t.W p+29*N₀-3*(η+3)^2*N₀+
  uhc t.tier.e*(t.tier.G:ℝ)-
  ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
  3*(z/n)^2*(3*aPq H₀ 4 t.Q+2*n*t.tier.G+2*aHA t.W p+n*(N₀+D.n0)+bn3 W₀ t.Q)+uc2 t.tier.e/n*aHA t.W pZ-cQp t.tier.e*(D.n0:ℝ) ≤
   (∑x∈MA t.W,t.uk6 x)+(∑x∈MA t.W,t.avI x):=by
  intro z n p η N₀
  simp only[uk6,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.gbW,t.cVV,t.dx8]

  have pay:=Finset.sum_le_sum (s:=MA t.W) (fun x _=>t.mK1 he safe x)
  have step:=t.frame.ein t.W t.ig t.ih p (fun u=>token D u+aCv D u)
  simp only[Nat.cast_add,Finset.sum_add_distrib, t.dx8,hUK t.W t.inc] at step
  have b:=mul_le_mul_of_nonneg_left step (by positivity:0≤3*(z/n)^2)
  simp only[Finset.sum_add_distrib,←Finset.mul_sum,hUK t.W t.inc] at pay
  unfold z
  unfold aHA at b
  unfold aHA
  dsimp only[n,N₀,p] at *
  linarith only [pay,b,t.dz7]

theorem uj4 (sd:aZq D T r U ℓ t.P t.Q) (he:t.tier.e=13∨t.tier.e=14) (gift:ℝ)
 (safe:t.dFv) (q:ℕ) (upper:gift≤8*((ℓ:ℝ)-q)-(D.n0:ℝ)*8/20)
 (cash:∀i:↥t.KT,(1476421:ℝ)-q≤∑j:I,((p₀ (some (DJ j)) i:ℝ)+(pZ (some (DJ j)) i:ℝ))):
 let z:=UT t.tier.e
 let η:=ue3 t.tier.e
 let ax:=aRi D T ℓ
 uc2 t.tier.e/8*gift+uc2 t.tier.e*(D.n0:ℝ)*8/160 ≤ uc2 t.tier.e/n₀*aHA t.W pZ+
  (6*(z/n₀)*η-6*(z/n₀)^2)*(aHA t.W p₀-n₀*ax):=by
 intro z η ax
 have b(i:↥t.KT):(1476421:ℝ)-q≤∑x∈MA t.W,((p₀ x i:ℝ)+(pZ x i:ℝ)):=by
  rw[b1j t.inc _ (by simp[anH]) (fun x off=>by simp[anH,u7v D T off,u7T D off])]
  exact cash i
 have p:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
 rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm] at p
 simp only [Finset.sum_add_distrib] at p
 have m:n₀*(1476421-q)≤aHA t.W p₀+aHA t.W pZ:=p
 have np:(70000000:ℝ)≤n₀:=by rw[Fintype.card_coe]; exact_mod_cast (show 70000000≤t.KT.card from t.n)
 have nn:0<n₀:=by linarith only[np]
 have r:uc2 t.tier.e/n₀≤6*(z/n₀)*η-6*(z/n₀)^2:=by
  rw[Fintype.card_coe] at np nn ⊢
  rcases he with e|e<;>norm_num[z,η,UT,ue3,uc2,e]<;>field_simp<;>linarith only[np]
 have w:=mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (t.fvf sd))
 have up:=hEA t.tier.e
 have g:=mul_le_mul_of_nonneg_left m (show 0≤uc2 t.tier.e/n₀ by positivity)
 have k:uc2 t.tier.e/n₀*n₀=uc2 t.tier.e:=div_mul_cancel₀ _ nn.ne'
 dsimp only[ax]
 rw[←mul_assoc,k] at g
 have u:uc2 t.tier.e/n₀*(n₀*aRi D T ℓ)=uc2 t.tier.e*(1476421-(ℓ:ℝ)):=by
  have dz:Df D T=0:=by rw[safe.1];simp[Df]
  rw[←mul_assoc,k,aRi,dz,Nat.cast_zero,sub_zero]
 linarith only[g,w,u,mul_le_mul_of_nonneg_left upper up.le]

theorem dHb (sd:aZq D T r U ℓ t.P t.Q) (he:t.tier.e=13∨t.tier.e=14) (gift budget:ℝ)
 (valid:t.bAh ℓ gift)
 (ax0:0≤aRi D T ℓ) (ax1:aRi D T ℓ≤1476421)
 (width:b+T.natDegree≤11650) (hht:H₀≤4596300)
 (bound:(∑x∈MA t.W,t.uk6 x)+(∑x∈MA t.W,t.avI x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=UT t.tier.e
 let η:ℝ:=ue3 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 let ax:=aRi D T ℓ
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-uc2 t.tier.e/8*gift+(if t.tier.e=14∧gift≠0 then (71:ℝ)/125*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 by_cases paidZero:gift=0
 ·simp only[paidZero,mul_zero,sub_zero,add_zero,ne_eq,not_true_eq_false,and_false,if_false]
  exact t.gah _ _ ax0 ax1 (t.fvf sd) width hht ((le_add_of_nonneg_right
   (Finset.sum_nonneg (fun x _=>t.hNU x))).trans bound)
 obtain ⟨safe,q,upper,cash⟩:=valid.resolve_left paidZero
 intro w ht z η r ax
 have p:=(t.lNi he safe).trans bound
 have paid:=t.uj4 sd he gift safe q upper cash
 have ne:70000000≤n₀:=by rw[Fintype.card_coe]; exact_mod_cast (show 70000000≤t.KT.card from t.n)
 have low:0≤2097152-(D.n0:ℝ)-D.n1+D.n0:=by
  have k:=D.asJ
  norm_num[N] at k
  have nn:(D.n1:ℝ)≤2097152:=by exact_mod_cast (by omega:D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1+D.n0≤2097152:=by linarith
 apply hRS z η (Fintype.card (↥t.KT)) w ht t.tier.G _
   (n₀*ax) _ ax r _
   (by unfold z UT;split_ifs<;>norm_num) (by unfold z UT;split_ifs<;>norm_num)
   (by unfold η ue3;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.gbX le_rfl
 ·norm_num only [aPq,bn3,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η ax
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have offset:(if t.tier.e=14∧gift≠0 then (71:ℝ)/125*D.n0 else 0)=
      cQp t.tier.e*(D.n0:ℝ)-uc2 t.tier.e*(D.n0:ℝ)*8/160:=by
   rcases he with h|h <;> norm_num[h,paidZero,cQp,uc2] <;> ring
  rw[offset]
  linear_combination (norm := ring_nf) p + paid <;> exact le_rfl
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsCashTotal70

section ProofsTopFour72
set_option maxHeartbeats 1500000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push.drO
open scoped Classical BigOperators
open Finset
variable {I:Type} [Fintype I]
local notation "J" => Fin 15
local notation "S" => J → I
local notation "N" => (Fintype.card I:ℝ)
private def charge (k:I→I→ℝ) (x:S):ℝ:=
 (∑a,∑b∈univ.erase a,k (x a) (x b))
private theorem bM0 (k:I→I→ℝ) (sym:∀i j,k i j=k j i) (x:S) (a:J) (i:I):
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
private theorem iIt (d r k:ℝ) (pos:0<r) (p:r*d≤k*(2-d)) (u:d≤1):
 (392*r)*d-r≤729*k:=by
 apply le_of_mul_le_mul_right _ (show 0<2-d by linarith)
 linarith only[p,mul_nonneg pos.le (sq_nonneg (14*d-1))]
/-- Weight each substitution by its normalized row. The overlap of two
rows subtracts from their bcb mass in the ultrametric estimate. -/
theorem select (pos:0<Fintype.card I) (k:I→I→ℝ) (sym:∀i j,k i j=k j i)
 (nn:∀i j,0≤k i j) (tri:∀i j l,min (k i l) (k j l)≤k i j):
 ∃x:S,∀a:J,(∑b∈univ.erase a,k (x a) (x b))≤27*(1/N)^2*(∑i,∑j,k i j):=by
 classical
 have p:0<N:=by exact_mod_cast pos
 haveI:Nonempty I:=Fintype.card_pos_iff.mp pos
 obtain ⟨x,_,opt⟩:=exists_min_image univ (charge k) univ_nonempty
 refine ⟨x,fun a=>?_⟩
 let D:=univ.erase a
 let row:=fun i:I=>∑b∈D,k i (x b)
 let r:=row (x a)
 have good(i:I):r≤row i:=by
  have z:=bM0 k sym x a i
  change _=2*(row i-r) at z
  linarith only[z,opt _ (mem_univ (Function.update x a i))]
 have nnk:0≤∑i,∑j,k i j:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>nn _ _
 change r≤_
 by_cases h:0<r
 case neg=>exact (le_of_not_gt h).trans (by positivity)
 let w:=fun i b=>k i (x b)/row i
 have wp (i b):0≤w i b:=div_nonneg (nn _ _) (h.le.trans (good i))
 have cap (i b):r*w i b≤k i (x b):=by
  refine (mul_le_mul_of_nonneg_right (good i) (wp i b)).trans ?_
  rw[show w i b=_ from rfl,mul_div_cancel₀ _ (h.trans_le (good i)).ne']
 have mass (i:I):(∑b∈D,w i b)=1:=by
  unfold w
  rw[←sum_div]
  exact div_self (h.trans_le (good i)).ne'
 have one (i:I) (b:J) (hb:b∈D):w i b≤1:=by
  rw[←mass i]
  exact single_le_sum (f:=w i) (fun j _=>wp i j) hb
 have pay (i j:I):392*r*(∑b∈D,w i b*w j b)-r≤729*k i j:=by
  apply iIt _ _ _ h
  ·calc
    _≤∑b∈D,k i j*(w i b+w j b-w i b*w j b):=by
      rw[mul_sum]
      apply sum_le_sum
      intro b hb
      rcases min_le_iff.mp (tri i j (x b)) with l|l
      ·linarith only[mul_le_mul_of_nonneg_right ((cap i b).trans l) (wp j b),
        mul_nonneg (nn i j) (mul_nonneg (wp i b) (sub_nonneg.mpr (one j b hb)))]
      linarith only[mul_le_mul_of_nonneg_right ((cap j b).trans l) (wp i b),
       mul_nonneg (nn i j) (mul_nonneg (wp j b) (sub_nonneg.mpr (one i b hb)))]
    _=k i j*(2-∑b∈D,w i b*w j b):=by rw[←mul_sum,sum_sub_distrib,sum_add_distrib,mass,mass];ring
  ·calc
    _≤∑b∈D,w i b:=sum_le_sum fun b hb=>mul_le_of_le_one_right (wp i b) (one j b hb)
    _=1:=mass i
 let col:=fun b=>∑i,w i b
 have kjK:(∑b∈D,col b)=N:=by
  unfold col
  rw[sum_comm]
  simp[mass]
 have cs:=Finset.sum_mul_sq_le_sq_mul_sq D (fun _=> (1:ℝ)) col
 have dc:D.card=14:=by simp[D]
 simp only[one_mul,one_pow,sum_const,dc,nsmul_eq_mul,mul_one,kjK] at cs
 norm_num at cs
 have sw:(∑b∈D,col b^2)=∑i,∑j,∑b∈D,w i b*w j b:=by
  unfold col
  simp only[pow_two,sum_mul,mul_sum]
  rw[sum_comm]
  exact sum_congr rfl fun i _=>by
   rw[sum_comm]
   exact sum_congr rfl fun j _=>sum_congr rfl fun b _=>mul_comm _ _
 rw[sw] at cs
 have key:=sum_le_sum (s:=univ) fun i _=>sum_le_sum (s:=univ) fun j _=>pay i j
 simp only[sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at key
 field_simp
 linarith only[mul_le_mul_of_nonneg_left cs h.le,key]
end ProximityPrize.SubmissionBinaryLower.Gy.Push.drO
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push.drO
open scoped Classical BigOperators
open Finset Polynomial
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] {J:Type} [DecidableEq J]
variable (x:F)
local notation (priority:=high) "Z" => (X-C x:F[X])
private theorem peel {m n:ℕ} {d p:F[X]} (lo:¬Z^(m+1)∣d) (h:Z^(m+n)∣d*p):Z^n∣p:=by
 by_cases pn:p=0
 ·simp[pn]
 have dn:d≠0:=fun e=>lo (by simp[e])
 rw[←le_rootMultiplicity_iff dn] at lo
 rw[←le_rootMultiplicity_iff (mul_ne_zero dn pn),rootMultiplicity_mul (mul_ne_zero dn pn)] at h
 rw[←le_rootMultiplicity_iff pn]
 omega
private theorem sample (f:F[X][X]) (L:ℕ) (y:J→F[X]) (d:J→J→ℕ)
 (s:Finset J) (deg:f.natDegree<s.card)
 (sep:∀i∈s,∀j∈s,i≠j→¬ Z^(d i j+1)∣y i-y j)
 (pay:∀i∈s,Z^(L+∑j∈s.erase i,d i j)∣f.eval (y i)):
 C (Z^L)∣f:=by
 induction s using Finset.strongInductionOn generalizing f with
 | _ s ih=>
  rcases s.eq_empty_or_nonempty with rfl|ne
  ·simp at deg
  obtain ⟨a,ha,EV⟩:=Finset.exists_max_image s (fun i=>∑j∈s.erase i,d i j) ne
  obtain ⟨g,eq⟩:=X_sub_C_dvd_sub_C_eval (p:=f) (a:=y a)
  have id(b:F[X]):f.eval b-f.eval (y a)=(b-y a)*g.eval b:=by
   simpa only[eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval b) eq
  have good:Z^L∣f.eval (y a):=
   (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (pay a ha)
  apply (dvd_sub_left (_root_.map_dvd C good)).mp
  rw[eq]
  apply dvd_mul_of_dvd_right
  by_cases zn:g=0
  ·simp[zn]
  have dt:=congrArg natDegree eq
  rw[natDegree_mul (X_sub_C_ne_zero _) zn,natDegree_X_sub_C] at dt
  have sz:=card_erase_add_one ha
  have df:=natDegree_sub_le f (C (f.eval (y a)))
  rw[natDegree_C,max_eq_left (Nat.zero_le _)] at df
  apply ih _ (erase_ssubset ha) g (by omega) (fun i hi j hj=>sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
  intro i hi
  obtain ⟨dif,im⟩:=mem_erase.mp hi
  have bb:=EV i im
  have d0:=dvd_sub (pay i im) ((pow_dvd_pow _ (Nat.add_le_add_left bb _)).trans (pay a ha))
  rw[id] at d0
  have e:a∈s.erase i:=mem_erase.mpr ⟨dif.symm,ha⟩
  have ds:=sum_erase_add (s.erase i) (d i) e
  rw[erase_right_comm] at ds
  apply peel x (sep i im a ha dif)
  rw[show d i a+(L+∑j∈(s.erase a).erase i,d i j)=L+∑j∈s.erase i,d i j by omega]
  exact d0
private theorem nvk {u v:F[X]} (B:F[X][X]) (L:ℕ)
 (nv:v.eval x≠0) (h:Z^L∣form B 14 u v) (bd:B.natDegree≤14):
 ∃y:F[X],Z^L∣B.eval y ∧ Z^L∣u-v*y:=by
 have cp:IsCoprime Z v:=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (by
   rw[dvd_iff_isRoot];exact nv)
 obtain ⟨a,w,eq⟩:=cp.pow_left (m:=L)
 have d:Z^L∣1-v*w:=⟨a,by linear_combination -eq⟩
 refine ⟨u*w,?_,?_⟩
 ·have dk (k:ℕ):Z^L∣1-(v*w)^k:=by
   induction k with
   | zero=>simp
   | succ k ih=>
    rw[show 1-(v*w)^(k+1)=1-v*w+v*w*(1-(v*w)^k) by ring]
    exact dvd_add d (dvd_mul_of_dvd_right ih _)
  apply (dvd_sub_left (dvd_mul_of_dvd_left h (w^14))).mp
  rw[eval_eq_sum_range' (Nat.lt_succ_of_le bd),form,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk=>?_
  have a:k≤14:=by have:=Finset.mem_range.mp hk;omega
  rw[show B.coeff k*(u*w)^k-B.coeff k*u^k*v^(14-k)*w^14=
    (B.coeff k*(u*w)^k)*(1-(v*w)^(14-k)) by
     rw[mul_pow,mul_pow,show w^14=w^(14-k)*w^k by rw[←pow_add,Nat.sub_add_cancel a]]
     ring]
  exact dvd_mul_of_dvd_right (dk _) _
 ·rw[show u-v*(u*w)=u*(1-v*w) by ring]
  exact dvd_mul_of_dvd_right d _
variable {I:Type} [Fintype I] [CharP F 2]
theorem nwo (B:F[X][X]) (T:F[X]) (U V:I→F[X]) (M:I→ℕ) (m L:ℕ)
 (bd:B.natDegree≤14) (tm:Z^m∣T) (pos:0<Fintype.card I)
 (nu:∀i,(U i).eval x≠0) (nv:∀i,(V i).eval x≠0)
 (val:∀i,Z^L∣form B 14 (U i) (V i))
 (cap:∀i,M i≤L)
 (kl:∀i j,(m:ℝ)≤kernel (fun i=>taylor x (U i)) (fun i=>taylor x (T*V i)) M i j):
 let δ:=27*((1/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel (fun i=>taylor x (U i)) (fun i=>taylor x (T*V i)) M i j)-m)
 (∃i,(M i:ℝ)≤m+δ)∨∃r:ℕ,(L:ℝ)≤r+δ∧C (Z^r)∣B:=by
 intro δ
 let u:=fun i=>taylor x (U i)
 let v:=fun i=>taylor x (T*V i)
 have uu (i:I):(u i).eval 0≠0:=by simp only[u,taylor_eval,zero_add];exact nu i
 classical
 let N:ℝ:=Fintype.card I
 have np:0<N:=by unfold N;exact_mod_cast pos
 let c:=fun i j=>u i*v j-v i*u j
 let q:=fun i j=>if c i j=0 then min (M i) (M j)
  else min (min (M i) (M j)) (rootMultiplicity 0 (c i j))
 have qeq (i j:I):(q i j:ℝ)=kernel u v M i j:=by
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
 have de(i j:I):(d i j:ℝ)=kernel u v M i j-m:=by
  rw[←qeq,←Nat.cast_sub (qlo i j)]
 have nn (i j:I):0≤(d i j:ℝ):=by positivity
 have qchar (i j:I) (w:ℕ):w≤q i j ↔ w≤M i ∧ w≤M j ∧ X^w∣c i j:=by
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
  have cp:IsCoprime (X:F[X]) (u l):=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact uu l)
  apply cp.pow_left.dvd_of_dvd_mul_left
  rw[show u l*c i j=u j*c i l-u i*c j l by unfold c;ring]
  exact dvd_sub (dvd_mul_of_dvd_right di _) (dvd_mul_of_dvd_right dj _)
 have tri (i j l:I):min (d i l:ℝ) (d j l:ℝ)≤(d i j:ℝ):=by
  exact_mod_cast (show min (d i l) (d j l)≤d i j by unfold d;have:=tree i j l;omega)
 obtain ⟨w,good⟩:=select pos (fun i j=>(d i j:ℝ)) (by intros i j;unfold d;rw[qs]) nn tri
 have sumd:(∑i,∑j,(d i j:ℝ))=(∑i,∑j,kernel u v M i j)-N*N*m:=by
  simp only[de,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,N,mul_assoc]
 let D:=fun i j=>d (w i) (w j)
 let R:=fun a=>∑b∈univ.erase a,D a b
 obtain ⟨a,_,ma⟩:=exists_max_image univ R univ_nonempty
 have bdR:(R a:ℝ)≤δ:=by
  have h:=good a
  rw[sumd,show 27*(1/N)^2*((∑i,∑j,kernel u v M i j)-N*N*m)=
    27*((1/N)^2*(∑i,∑j,kernel u v M i j)-m) by field_simp] at h
  exact_mod_cast h
 by_cases large:∃i,(M i:ℝ)≤m+δ
 ·exact .inl large
 push Not at large
 have small(i:I):m+R a<M i:=by
  exact_mod_cast (show (m:ℝ)+R a<M i by linarith only[large i,bdR])
 refine .inr ⟨L-R a,?_,?_⟩
 ·have h:(L:ℝ)≤((L-R a:ℕ):ℝ)+R a:=by exact_mod_cast (by omega:L≤L-R a+R a)
  linarith only[h,bdR]
 choose y hit approx using fun i=>nvk x B L (nv i) (val i) bd
 apply sample x B (L-R a) (fun i=>y (w i)) D univ (by simpa using Nat.lt_succ_of_le bd)
 ·intro i _ j _ ij abl
  have ds:D i j≤R a:=(single_le_sum (f:=D i) (fun b _=>Nat.zero_le _) (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)).trans (ma i (mem_univ _))
  have up:D i j+1≤L:=by have:=small (w i);have:=cap (w i);omega
  have dvd:Z^(D i j+1)∣U (w i)*V (w j)-V (w i)*U (w j):=by
   have sd:Z^(D i j+1)∣U (w i)-V (w i)*y (w i):=(pow_dvd_pow _ up).trans (approx _)
   have td:Z^(D i j+1)∣U (w j)-V (w j)*y (w j):=(pow_dvd_pow _ up).trans (approx _)
   rw[show U (w i)*V (w j)-V (w i)*U (w j)=
     (U (w i)-V (w i)*y (w i))*V (w j)-V (w i)*(U (w j)-V (w j)*y (w j))+
     V (w i)*V (w j)*(y (w i)-y (w j)) by ring]
   exact dvd_add (dvd_sub (dvd_mul_of_dvd_left sd _) (dvd_mul_of_dvd_right td _)) (dvd_mul_of_dvd_right abl _)
  have det:X^(m+(D i j+1))∣c (w i) (w j):=by
   unfold c u v
   rw[←taylor_mul,←taylor_mul,←map_sub,
    show U (w i)*(T*V (w j))-T*V (w i)*U (w j)=T*(U (w i)*V (w j)-V (w i)*U (w j)) by ring]
   apply (Ew.uqU _ _ _).mpr
   rw[pow_add]
   exact mul_dvd_mul tm dvd
  have jR: m+(D i j+1)≤q (w i) (w j):=
   (qchar _ _ _).mpr ⟨by have:=small (w i);omega,by have:=small (w j);omega,det⟩
  unfold D d at jR
  omega
 intro i hi
 apply (pow_dvd_pow _ _).trans (hit (w i))
 change L-R a+R i≤L
 have:=ma i hi
 have:=small (w i)
 have:=cap (w i)
 omega
end ProximityPrize.SubmissionBinaryLower.Gy.Push.drO
end
end ProofsTopFour72
set_option maxHeartbeats 1600000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push.drO
open Polynomial Gj
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2] {T P V:F[X]} {g h f A:F[X][X]}
local notation "φ" => algebraMap F[X] (FractionRing F[X])
local notation "ev("y")" => eval₂RingHom φ y
def adj (T:F[X]) (g h f:F[X][X]):F[X][X]:=
 g^2*h*(C (hasseDeriv 1 T)*f+C (hasseDeriv 2 T)*X*h)
def aWx (T:F[X]) (g h f A:F[X][X]):F[X][X]:=C T*A+h*adj T g h f
theorem m6N (T:F[X]) (gd:g.natDegree≤0) (hd:h.natDegree=4) (fd:f.natDegree≤5):
 (adj T g h f).natDegree≤9:=by
 have a:(C (hasseDeriv 2 T)*X*h).natDegree≤5:=
  natDegree_mul_le.trans (by have:=natDegree_C_mul_le (hasseDeriv 2 T) (X:F[X][X]);rw[natDegree_X] at this;omega)
 have b:(C (hasseDeriv 1 T)*f+C (hasseDeriv 2 T)*X*h).natDegree≤5:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans fd) a)
 have c:(g^2*h).natDegree≤4:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 exact natDegree_mul_le.trans (by omega)
theorem hYl (tn:T≠0) (gd:g.natDegree≤0) (hd:h.natDegree=4) (fd:f.natDegree≤5)
 (ad:A.natDegree=14):
 (aWx T g h f A).natDegree=14 ∧ (aWx T g h f A).coeff 14=T*A.coeff 14:=by
 have sm:(h*adj T g h f).natDegree<14:=
  lt_of_le_of_lt natDegree_mul_le (by have:=m6N T gd hd fd;omega)
 have top:(aWx T g h f A).coeff 14=T*A.coeff 14:=by
  rw[aWx,coeff_add,coeff_eq_zero_of_natDegree_lt sm,add_zero,coeff_C_mul]
 refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ad.le) sm.le)) ?_,top⟩
 rw[top]
 exact mul_ne_zero tn (by rw[←ad,coeff_natDegree];apply leadingCoeff_ne_zero.mpr;intro e;rw[e,natDegree_zero] at ad;omega)
theorem nwV {d:Om (FractionRing F[X])} (N:Ra (F:=F) d)
 (gd:g.natDegree≤0) (hd:h.natDegree=4) (fd:f.natDegree≤5)
 (ad:A.natDegree=14) (tn:T≠0) (vn:V≠0)
 (eq:let y:=φ P/φ (T*V)
     ev(y) f=ev(y) h*d.d1 y ∧ ev(y) A=(ev(y) g)^2*(ev(y) h)^3*d.d2 y):
 form (aWx T g h f A) 14 P (T*V)*V^3=
  (T*V)^2*form g 0 P (T*V)^2*form h 4 P (T*V)^3*bQG P V:=by
 let y:=φ P/φ (T*V)
 have nt:φ T≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero tn)
 have ee:φ P/φ V=φ T*y:=by unfold y;rw[map_mul];field_simp
 have k:ev(y) (aWx T g h f A)=ev(y) g^2*ev(y) h^3*d.d2 (φ T*y):=by
  simp only[aWx,adj,map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,d.m2,N.map1,N.map2]
  change ev(y) f=ev(y) h*d.d1 y ∧ ev(y) A=(ev(y) g)^2*(ev(y) h)^3*d.d2 y at eq
  simp only[coe_eval₂RingHom] at eq
  rw[eq.1,eq.2]
  ring
 apply IsFractionRing.injective F[X] (FractionRing F[X])
 have qn:=mul_ne_zero tn vn
 rw[map_mul,cqj _ _ _ qn (hYl tn gd hd fd ad).1.le,k,map_pow,
    map_mul φ _ (bQG P V),map_mul φ _ (form h 4 P (T*V)^3),map_mul φ ((T*V)^2),map_pow φ (T*V) 2,map_pow φ (form g 0 P (T*V)),map_pow φ (form h 4 P (T*V)),cqj _ _ _ qn gd,
    cqj _ _ _ qn hd.le,iaN N _ _ vn,ee]
 unfold y
 ring
variable (x:F)
local notation (priority:=high) "Z" => (X-C x:F[X])
theorem nxe (B:F[X][X]) (bd:B.natDegree=14):
 form (B.scaleRoots T) 14 P V=form B 14 P (T*V):=by
 unfold form
 apply Finset.sum_congr rfl
 intro i hi
 rw[coeff_scaleRoots,bd,mul_pow]
 ring
theorem nwn {d:Om (FractionRing F[X])} (N:Ra (F:=F) d)
 (gd:g.natDegree≤0) (hd:h.natDegree=4) (fd:f.natDegree≤5)
 (ad:A.natDegree=14) (tn:T≠0) (vx:V.eval x≠0)
 (eq:let y:=φ P/φ (T*V)
     ev(y) f=ev(y) h*d.d1 y ∧ ev(y) A=(ev(y) g)^2*(ev(y) h)^3*d.d2 y)
 (j u v:ℕ) (tj:Z^j∣T) (gv:Z^v∣g.coeff 0) (ao9:Z^(4*j+u)∣form h 4 P (T*V)):
 Z^(14*j+3*u+2*v)∣form ((aWx T g h f A).scaleRoots T) 14 P V:=by
 have vn:V≠0:=fun e=>vx (by rw[e,eval_zero])
 have cp:IsCoprime Z V:=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (by rw[dvd_iff_isRoot];exact vx)
 rw[nxe _ (hYl tn gd hd fd ad).1]
 apply (cp.pow_left.pow_right (n:=3)).dvd_of_dvd_mul_right
 rw[nwV N gd hd fd ad tn vn eq,show form g 0 P (T*V)=g.coeff 0 by simp[form],
   show 14*j+3*u+2*v=j*2+v*2+(4*j+u)*3 by omega,pow_add,pow_add, pow_mul,pow_mul,pow_mul]
 exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left tj V) 2)
   (pow_dvd_pow_of_dvd gv 2)) (pow_dvd_pow_of_dvd ao9 3)) _
theorem factor (tn:T≠0) (gd:g.natDegree≤0) (hd:h.natDegree=4) (fd:f.natDegree≤5)
 (ad:A.natDegree=14) {G:F[X]} (fac:C (T^4*G)∣h.scaleRoots T)
 {r:ℕ} (pay:C (Z^r)∣(aWx T g h f A).scaleRoots T):
 Z^r∣T*A.coeff 14 ∧ G^14*(Z^r)^4∣T^4*resultant h A 4 14:=by
 obtain ⟨bd,btop⟩:=hYl tn gd hd fd ad
 constructor
 ·rw[←btop,←show ((aWx T g h f A).scaleRoots T).coeff 14=(aWx T g h f A).coeff 14 by rw[coeff_scaleRoots,bd];simp]
  exact (C_dvd_iff_dvd_coeff _ _).mp pay _
 have k:=resultant_scaleRoots h (aWx T g h f A) T
 rw[natDegree_scaleRoots,natDegree_scaleRoots,hd,bd] at k
 rw[aWx,resultant_add_mul_right _ _ _ _ _ (by have:=m6N T gd hd fd;omega) hd.le,
    resultant_C_mul_right] at k
 apply (mul_dvd_mul_iff_left (pow_ne_zero (4*14) tn)).mp
 rw[←k]
 obtain ⟨H,eh⟩:=fac
 obtain ⟨B,eb⟩:=pay
 unfold aWx at eb
 rw[eh]
 rw[eb,resultant_C_mul_left,resultant_C_mul_right,mul_pow,←pow_mul]
 exact ⟨resultant H B 4 14,by ring⟩
variable {I:Type} [Fintype I] {P Q:I→F[X]} {w G H J:ℕ}
theorem nzh (x:F) {d:Om (FractionRing F[X])} (N:Ra (F:=F) d)
 (fr:Frame w G H J 14 g h A P Q)
 (fd:f.natDegree≤5) (ad:A.natDegree=14) (tn:T≠0) (tx:T.eval x=0)
 (eq:∀i,let y:=φ (P i)/φ (Q i)
     ev(y) f=ev(y) h*d.d1 y ∧ ev(y) A=(ev(y) g)^2*(ev(y) h)^3*d.d2 y)
 (pos:0<Fintype.card I) (den:∀i,T∣Q i) (sp:∀i,bNw h g T (Q i))
 {U:F[X]} (du:U∣T) (fac:C (T^4*U)∣h.scaleRoots T)
 (va:∀i,agb w H 4 h P Q (some x) i=4*rootMultiplicity x T+rootMultiplicity x U)
 (M:I→ℕ) (mc:∀i,M i=3*(4*rootMultiplicity x T+rootMultiplicity x U)+2*ald w G g (some x))
 (kl:∀i j,(rootMultiplicity x T:ℝ)≤kernel (up w P Q (some x)) (dn Q (some x)) M i j):
 let m:ℝ:=rootMultiplicity x T
 let u:ℝ:=rootMultiplicity x U
 let v:ℝ:=ald w G g (some x)
 let δ:=27*((1/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel (up w P Q (some x)) (dn Q (some x)) M i j)-m)
 11*m+3*u+2*v≤δ ∨
 (13*m+3*u+2*v≤rootMultiplicity 0 ((RG w J A (some x)).coeff 14)+δ ∧
  52*m+26*u+8*v≤aSx w H J 14 h A (some x)+4*δ):=by
 intro m u v δ
 let j:=rootMultiplicity x T
 let a:=rootMultiplicity x U
 let b:=ald w G g (some x)
 let B:=(aWx T g h f A).scaleRoots T
 have gd:=fr.sheet.gd
 have hd:=fr.hd
 have bd:B.natDegree≤14:=by unfold B;rw[natDegree_scaleRoots,(hYl tn gd hd fd ad).1]
 choose V q using den
 have nu(i:I):(P i).eval x≠0:=(fr.sheet.pq i x).resolve_right (by rw[q,eval_mul,tx,zero_mul];simp)
 have nv(i:I):(V i).eval x≠0:=by
  obtain ⟨R,div,_,XA,_⟩:=sp i
  rw[q,mul_comm R,mul_dvd_mul_iff_left tn] at div
  exact (cal (XA.of_isCoprime_of_dvd_left div) x).resolve_right (not_not.mpr tx)
 have vv(i:I):(X-C x)^(14*j+3*a+2*b)∣form B 14 (P i) (V i):=by
  have e:=eq i
  rw[q] at e
  refine nwn x N gd hd fd ad tn (nv i) e j a b (pow_rootMultiplicity_dvd T x) ?_ ?_
  ·unfold b ald
   rw[bdf,bhQ fr.nz]
   exact pow_rootMultiplicity_dvd _ _
  have z:=va i
  rw[agb,up,dn,aIo _ fr.hc (fr.sheet.pd i),bhQ (fr.fn i)] at z
  rw[←q,←show rootMultiplicity x (form h 4 (P i) (Q i))=4*j+a from z]
  exact pow_rootMultiplicity_dvd _ _
 have dnEq:dn Q (some x)=fun i=>taylor x (T*V i):=by funext i;rw[←q];rfl
 have win:=nwo x B T P V M j (14*j+3*a+2*b) bd (pow_rootMultiplicity_dvd _ _) pos nu nv vv
   (by intro i;rw[mc];unfold j a b;omega) (by rw[←dnEq];exact kl)
 rw[←dnEq] at win
 change (∃i,(M i:ℝ)≤m+δ)∨∃r:ℕ,((14*j+3*a+2*b:ℕ):ℝ)≤r+δ∧C ((X-C x)^r)∣B at win
 rcases win with ⟨i,hi⟩|⟨r,hr,pr⟩
 ·left
  rw[mc] at hi
  push_cast at hi
  unfold m u v
  linarith only[hi]
 right
 obtain ⟨top,res⟩:=factor x tn gd hd fd ad fac pr
 have an:A.coeff 14≠0:=by rw[←ad,coeff_natDegree];apply leadingCoeff_ne_zero.mpr;intro e;rw[e,natDegree_zero] at ad;omega
 have atp: r≤j+rootMultiplicity x (A.coeff 14):=by
  unfold j
  rw[←rootMultiplicity_mul (mul_ne_zero tn an),le_rootMultiplicity_iff (mul_ne_zero tn an)]
  exact top
 have arp:14*a+4*r≤4*j+rootMultiplicity x (resultant h A 4 14):=by
  have nz:=mul_ne_zero (pow_ne_zero 4 tn) fr.rn
  unfold j
  rw[←aoV.u4t x tn,←rootMultiplicity_mul nz,le_rootMultiplicity_iff nz,pow_add,mul_comm 14,mul_comm 4,
     pow_mul,pow_mul]
  exact (mul_dvd_mul (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd U x) 14) (dvd_refl _)).trans res
 have atp':(r:ℝ)≤m+rootMultiplicity x (A.coeff 14):=by unfold m;exact_mod_cast atp
 have arp':14*u+4*(r:ℝ)≤4*m+rootMultiplicity x (resultant h A 4 14):=by unfold m u;exact_mod_cast arp
 push_cast at hr
 change 14*m+3*u+2*v≤r+δ at hr
 unfold aSx
 rw[fr.fyN,bhQ fr.rn,bdf,bhQ an]
 constructor <;>linarith only[atp',arp',hr]
end ProximityPrize.SubmissionBinaryLower.Gy.Push.drO
end

section ProofsFlexRebate60
section UnitFlexShared60
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace aG5
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem ljj [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ze:z=uzk e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤(if e=13 then 1/2 else 31/2)*(c:ℝ)+(if e=13 then 10 else 19)*t:=by
  exact ljg pos (.inr ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end aG5
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem hSi [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=uzk e)
  (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
   X^(2*api T x)*form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣RG w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
   aSx w H J e h B x-3*(z/n)^2*(∑i,∑j,aDV w G H g h P Q p x i j)
    ≤(if e=13 then 1/2 else 31/2)*(c:ℝ)+(if e=13 then 10 else 19)*api T x:=by
  have n:=aUL f.btC.gn w H x
  obtain ⟨c,u,v,pr⟩:=aSB n.1
  have bd:(RG w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (aUL bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.b0j x
  have fn (i:I):form (RG w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,aIo 4 f.hc (f.sheet.pd i)]
   exact ay3 (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold agb at raw
  rw[v] at fn raw
  unfold aDV agb aSx
  rw[pe,v]
  have pay:=aG5.ljj (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=RG w J B x) (v:=ald w G g x) (t:=api T x) pos ze lo hi hd bd rn pr (f.bPQ x)
   (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
section
theorem dGP (e:ℕ) (lo:13≤e) (hi:e≤15) (n v j u a k q c t:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (te:a=n*(4*j+u)) (ke:n*n*j≤k)
  (kO:6*(uzk e/n)*a+v-q-3*(uzk e/n)^2*k≤(if e=13 then 1/2 else 31/2)*c+(if e=13 then 10 else 19)*t):
  6*(UT e/n)*a+v-q-3*(UT e/n)^2*k≤
    (if e=13 then 1/2 else 31/2)*c+(if e=13 then 10 else 19)*t+(if e=13 then 33/2 else if e=14 then 14 else 12)*u-(if e=13 then 3027/200 else 44)*j:=by
  rw[te] at kO ⊢
  have p:=mul_nonneg (sq_nonneg n) jj
  have pu:=mul_nonneg (sq_nonneg n) uu
  interval_cases e <;> norm_num[UT,uzk] at kO ⊢ <;> field_simp at kO ⊢ <;> linarith only[p,pu,ke,kO]
end
section
open Polynomial ubi Ew Od.SV
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2] {I:Type}
theorem hOJ {r:L[X]} (rn:r≠0) (x:L) (n:ℕ):
  rootMultiplicity x (r^n)=n*rootMultiplicity x r:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n rn) rn),ih,Nat.succ_mul]
theorem hUi {r U f C₀ M:L[X]} (x:L) (rx:r.eval x=0)
  (cp:IsCoprime r C₀) (cm:IsCoprime r M) (fn:f≠0) (eq:C₀^4*f=r^4*U*M):
  rootMultiplicity x f=4*rootMultiplicity x r+rootMultiplicity x U:=by
  have ok (A:L[X]) (p:IsCoprime r A):A.eval x≠0:=by
    obtain ⟨a,b,e⟩:=p
    intro h
    have c:=congrArg (eval x) e
    simp only[eval_add,eval_mul,rx,h,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have cn:C₀≠0:=fun h=>ok C₀ cp (by rw[h,eval_zero])
  have k:=mul_ne_zero (pow_ne_zero 4 cn) fn
  have lr:=k
  rw[eq] at k
  have rr:=left_ne_zero_of_mul k
  have rn:r≠0:=fun h=>left_ne_zero_of_mul rr (by rw[h];norm_num)
  have b:=congrArg (rootMultiplicity x) eq
  rw[rootMultiplicity_mul lr,rootMultiplicity_mul k,rootMultiplicity_mul rr,hOJ rn,
   hOJ cn,rootMultiplicity_eq_zero (show ¬C₀.IsRoot x from ok C₀ cp),
   rootMultiplicity_eq_zero (show ¬M.IsRoot x from ok M cm)] at b
  omega
theorem hzj {r:L[X]} (P Q:I→ L[X]) (M:I→ℕ) (w:ℕ) (x:L)
  (mh:∀i,rootMultiplicity x r≤M i)
  (div:∀i j,r∣P i*Q j-Q i*P j) (i j:I):
  (rootMultiplicity x r:ℝ)≤kernel (up w P Q (some x)) (dn Q (some x)) M i j:=by
  have m:=le_min (mh i) (mh j)
  let V:=P i*Q j-Q i*P j
  have ee:up w P Q (some x) i*dn Q (some x) j-dn Q (some x) i*up w P Q (some x) j=
    uni 0 V (some x):=by
   change Xd x (P i)*Xd x (Q j)-Xd x (Q i)*Xd x (P j)=Xd x (P i*Q j-Q i*P j)
   rw[map_sub,map_mul,map_mul]
  rw[kernel,ee]
  split
  ·exact Nat.cast_le.mpr m
  rename_i ne
  have vn:V≠0:=fun e=>ne (by rw[e,uni,map_zero])
  rw[bhQ vn]
  exact Nat.cast_le.mpr (le_min m ((le_rootMultiplicity_iff vn).mpr
   ((pow_rootMultiplicity_dvd r x).trans (div i j))))
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open DF (ais)
open ugW
variable {ℓ:ℕ} (sd:aZq D T r U ℓ t.P t.Q)
include sd
theorem cxE (x:L) (rx:(μ r).eval x=0):¬∃i,DJ i=x:=by
  rintro ⟨i,rfl⟩
  change (r.map ι).eval _=0 at rx
  rw[DJ,eval_map_apply] at rx
  exact usH sd.rc i ((_root_.map_eq_zero_iff ι (ι).injective).mp rx)
theorem ugd (x:L) (rx:(μ r).eval x=0) (i:↥t.KT):
  agb W₀ H₀ 4 h₀ t.P t.Q (some x) i=4*ordK(x,r)+ordK(x,U):=by
  rw[agb,up,dn,aIo _ t.frame.hc (t.frame.sheet.pd i),bhQ (t.frame.fn i)]
  obtain ⟨C₀,M,cp,cm,eq⟩:=sd.val i
  exact hUi x rx cp cm (t.frame.fn i) eq
theorem UD:
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,r))=r.natDegree:=by
  have inc:(μ r).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have rx:(μ r).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   have non:0<t.KT.card:=lt_of_lt_of_le (by decide:0<70000000) t.n
   obtain ⟨y,hy⟩:=Finset.card_pos.mp non
   let i:↥t.KT:=⟨y,hy⟩
   refine Finset.mem_filter.mpr ⟨t.ih i (Multiset.mem_toFinset.mpr ((mem_roots (t.frame.fn i)).mpr ?_)),?_⟩
   ·obtain ⟨C₀,M,cp,cm,eq⟩:=sd.val i
    have h:=congrArg (eval x) eq
    rw[eval_mul,eval_pow,eval_mul,eval_mul,eval_pow,rx] at h
    have k:C₀.eval x≠0:=by
     obtain ⟨a,b,u⟩:=cp
     intro v
     have c:=congrArg (eval x) u
     simp only[eval_add,eval_mul,rx,v,mul_zero,add_zero,eval_one,zero_ne_one] at c
    change eval x _=0
    simpa only [zero_pow (by decide:4≠0),zero_mul,mul_eq_zero,or_iff_right (pow_ne_zero 4 k)] using h
   rw[token,bOJ D (t.cxE sd x rx)];omega
  have z:=cTX _ (μ r) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexShared60

section UnitFlexRebate60
section EarlierProof
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I] [Infinite L]
variable {P Q:I→ L[X]} {M:I→ℕ} {B:L[X][X]}
/-- The determinant and the degree bound control the abl sum of contacts. -/
theorem lqR (n j u c v K R:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:c≤u) (uj:u≤j) (det:n*n*j≤K) (vol:v=0)
  (kO:6*(4/n)*(n*(4*j+u))+20/3*v-R-3*(4/n)^2*K≤0*c+14/3*0):
  6*(UT 14/n)*(n*(4*j+u))+uhc 14*v-R-3*(UT 14/n)^2*K≤
   31*u-7139/100*j:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at kO ⊢
  norm_num[UT,uhc] at kO k vol ⊢
  linarith only[vol,k,kO,jj,uu,cu,uj]

/-- On the denominator divisor the bx1 order is at most its
multiplicity.  The residual aed still forces a negative contribution. -/
theorem lqT (n j u c v K R qcost alW:ℝ) (nl:0≤alW) (tr:let δ:=27*((1/n)^2*K-j)
   11*j+3*u+2*v≤δ ∨ (13*j+3*u+2*v≤alW*(500/2317)+δ ∧ 52*j+26*u+8*v≤R+4*δ)) (vv:0≤v) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:3*c≤3*j+qcost) (nn:0≤qcost) (uj:u≤j) (det:n*n*j≤K) (vol:v=0 ∨ 11*j+3*u+2*v≤14*(1/n)^2*K)
  (kO:6*((13/3)/n)*(n*(4*j+u))+8*v-R-3*((13/3)/n)^2*K≤4*j):
  6*(UT 14/n)*(n*(4*j+u))+uhc 14*v-R-3*(UT 14/n)^2*K≤
   (-136)*j+27/2*u+(5)*qcost+alW:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at kO ⊢
  norm_num[UT,uhc] at kO k vol ⊢
  norm_num at tr
  rcases tr with h|⟨a,b⟩
  ·linarith only[h,k,kO,jj,uu,nn,nl,vv,uj]
  rcases vol with w|w <;>linarith only[a,b,k,jj,uu,nn,vv,w]

namespace Frame
variable {w G H J e:ℕ} {g h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem jaL (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ) (zero:ald w G g x=0)
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
    form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,agb w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,aDV w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣RG w H h x ∧
  (c≤u₀ → u₀≤j →
   let n:ℝ:=Fintype.card I
   6*(UT e/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
    aSx w H J e h B x-3*(UT e/n)^2*(∑i,∑l,aDV w G H g h P Q p x i l)
      ≤31*u₀-7139/100*j):=by
  subst e
  have n:=aUL f.btC.gn w H x
  obtain ⟨c,u,v,pr⟩:=aSB n.1
  have bd:(RG w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (aUL bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.b0j x
  have fn (i:I):form (RG w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,aIo 4 f.hc (f.sheet.pd i)]
   exact ay3 (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro cu uj N
  have sum:(∑i,(agb w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine lqR N j u₀ c _ _ _ (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) (by exact_mod_cast cu) (by exact_mod_cast uj) ke ?_ ?_
  ·exact_mod_cast zero
  rw[←sum]
  rw[v] at hd rn
  unfold agb at raw
  rw[v] at fn raw
  unfold aDV agb aSx
  rw[pe,v]
  have pay:=aG5.hFj (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=RG w J B x)
   (v:=ald w G g x) (t:=0) (e:=14) (bound:=0) (z:=4) (rate:=20/3)
   pos ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩ (by decide) (by decide) hd bd rn pr (f.bPQ x)
   (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x) fn (by simpa using raw)
  simpa only[N,Nat.cast_zero,mul_zero,if_neg (by decide:¬(14:ℕ)=13)] using pay
include f in
theorem lKo (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ)
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
    X^j*form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,agb w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,aDV w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣RG w H h x ∧
  (∀qcost:ℝ,0≤qcost → 3*(c:ℝ)≤3*j+qcost → u₀≤j →
   ∀alW:ℝ,0≤alW →
   let n:ℝ:=Fintype.card I
   (let δ:=27*((1/n)^2*(∑i,∑l,aDV w G H g h P Q p x i l)-j)
    let v:ℝ:=ald w G g x
    11*(j:ℝ)+3*u₀+2*v≤δ ∨ (13*(j:ℝ)+3*u₀+2*v≤alW*(500/2317)+δ ∧ 52*(j:ℝ)+26*u₀+8*v≤aSx w H J e h B x+4*δ)) →
   6*(UT e/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
    aSx w H J e h B x-3*(UT e/n)^2*(∑i,∑l,aDV w G H g h P Q p x i l)
      ≤(-136)*j+27/2*u₀+(5)*qcost+alW):=by
  subst e
  have n:=aUL f.btC.gn w H x
  obtain ⟨c,u,v,pr⟩:=aSB n.1
  have bd:(RG w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (aUL bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.b0j x
  have fn (i:I):form (RG w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,aIo 4 f.hc (f.sheet.pd i)]
   exact ay3 (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro qcost nn cu uj alW nl N alt
  have sum:(∑i,(agb w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine lqT N j u₀ c _ _ _ qcost alW nl alt (Nat.cast_nonneg (ald w G g x)) (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) cu nn (by exact_mod_cast uj) ke ?_ ?_
  ·by_cases zero:ald w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have prB:=f.bPQ x (Nat.pos_of_ne_zero zero)
   unfold aDV
   rw[pe]
   have d:=hHB (P:=up w P Q x) (Q:=dn Q x)
     (M:=aoi (agb w H 4 h P Q x) (fun _=>0) (ald w G g x))
     pos bd prB (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x)
     (11*j+3*u₀+2*ald w G g x)
     (fun i=>by rw[aoi,val];omega)
     (fun i=>by
       have h0:=raw i
       rw[val,show 3*(4*j+u₀)+2*ald w G g x=j+(11*j+3*u₀+2*ald w G g x) by omega,
         pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h0
       exact h0)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold agb at raw
  rw[v] at fn raw
  unfold aDV agb aSx
  rw[pe,v]
  have pay:=aG5.hFj (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=RG w J B x)
   (v:=ald w G g x) (t:=j) (e:=14) (bound:=0) (z:=13/3) (rate:=8)
   pos ⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩ (by decide) (by decide) hd bd rn pr (f.bPQ x)
   (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x) fn (by simpa using raw)
  simpa only[N,zero_mul,zero_add] using pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open DF (ais)
open ugW
variable {ℓ:ℕ} (sd:aZq D T r U ℓ t.P t.Q)
include NL sd in
theorem dsC (rn:r≠0) (rt:IsCoprime r T) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (rx:(μ r).eval x=0):
  t.avo (some x)≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7139/100 else 40)*ordK(x,r):=by
  have off:=t.cxE sd x rx
  have tx:token D (some x)=0:=by rw[token,bOJ D off]
  let p:=anH t.P t.Q (target D) (arA D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,anH,u7v D T off,ite_self]
  have n:0< Fintype.card (↥t.KT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,kO⟩:=t.frame.hSi n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:c≤ordK(x,U):=eC7 aux x div (by rw[aum];exact rx)
  let N:ℝ:=Fintype.card (↥t.KT)
  let a':=agb W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=aDV W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,r)+ordK(x,U)):=by
   simp only[a',t.ugd sd x rx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.KT):(ordK(x,r):ℝ)≤k i j:=by
   apply hzj t.P t.Q _ W₀ x _ sd.det
   intro l
   rw[aoi,t.ugd sd x rx l]
   omega
  have ke:N*N*ordK(x,r)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  have tz:ordK(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    have g:=IsCoprime.map rt μ
    obtain ⟨i,j,h⟩:=g
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx, mul_zero] at f
    exact zero_ne_one f
  by_cases he:t.tier.e=14
  ·have tz':api (μ T) (some x)=0:=tz
   by_cases vp:0<ald W₀ t.tier.G a (some x)
   ·have jp:0<ordK(x,r):=(rootMultiplicity_pos (Polynomial.map_ne_zero rn)).mpr rx
    have un(i:↥t.KT):(dn t.Q (some x) i).eval 0≠0:=by
     change (taylor x (t.Q i)).eval 0≠0
     rw[taylor_eval,zero_add]
     obtain ⟨z,w,e⟩:=sd.XA i
     intro h
     have eq:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,h,mul_zero,zero_add,eval_one] at eq
     exact zero_ne_one eq
    have det(i l:↥t.KT):X^ordK(x,r)∣up W₀ t.P t.Q (some x) i*dn t.Q (some x) l-
       dn t.Q (some x) i*up W₀ t.P t.Q (some x) l:=by
     change X^ordK(x,r)∣Xd x (t.P i)*Xd x (t.Q l)-Xd x (t.Q i)*Xd x (t.P l)
     rw[←map_mul,←map_mul,←map_sub]
     have z:=_root_.map_dvd (Xd x) ((pow_rootMultiplicity_dvd (μ r) x).trans (sd.det i l))
     rw[map_pow,map_sub,show Xd x X=X+C x by exact taylor_X x,show Xd x (C x)=C x by exact taylor_C x x,add_sub_cancel_right] at z
     exact z
    have bound:=t.frame.jaM (f:=D.f0.map μ) NL n he x (ordK(x,r)) (ordK(x,U)) jp vp p px
      (t.ugd sd x rx) kl un det (t.cqr he) t.ct.fc t.eq
    unfold avo
    apply sub_le_iff_le_add.mpr
    unfold uk6
    simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,tx,
     Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
    simp only[aDV,px] at bound
    rw[tz,Nat.cast_zero,mul_zero,add_zero]
    simp [he] at bound ⊢
    exact bound
   obtain ⟨c',dv,rate⟩:=t.frame.jaL n he (some x) (ordK(x,r)) (ordK(x,U))
    (by omega) (by simpa only[tz',mul_zero,pow_zero,one_mul] using t.raw NL (some x)) p px
    (t.ugd sd x rx) ke
   have xu:ordK(x,U)≤ordK(x,r):=
    (le_rootMultiplicity_iff (Polynomial.map_ne_zero rn)).mpr
      ((pow_rootMultiplicity_dvd (μ U) x).trans (map_dvd μ sd.uv68))
   have bound:=rate (eC7 aux x dv (by rw[aum];exact rx)) xu
   apply (t.u7b _).trans
   unfold uk6
   simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,tx,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[aDV,px] at bound
   rw[tz,Nat.cast_zero,mul_zero,add_zero]
   simp [he] at bound ⊢
   exact bound
  apply (t.u7b _).trans
  simp only [if_neg he]
  have pay:=dGP t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke kO
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+(if t.tier.e=13 then 10 else 19)*api (μ T) (some x)+
    (if t.tier.e=13 then 33/2 else if t.tier.e=14 then 14 else 12)*ordK(x,U)-(if t.tier.e=13 then 3027/200 else 44)*ordK(x,r)≤
    (if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)-(if t.tier.e=13 then 3027/200 else 40)*ordK(x,r):=by
   rw[show api (μ T) (some x)=ordK(x,T) from rfl]
   have hc:(c:ℝ)≤ordK(x,U):=by exact_mod_cast ch
   have hu:0≤(ordK(x,U):ℝ):=Nat.cast_nonneg _
   have ht:0≤(ordK(x,T):ℝ):=Nat.cast_nonneg _
   rw[tz,Nat.cast_zero]
   split_ifs <;> linarith only[hc,hu,Nat.cast_nonneg (α:=ℝ) (ordK(x,r))]
  unfold uk6
  simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,aDV,px] at pay
  simp only [if_neg he] at e pay
  exact pay.trans e
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexRebate60
end ProofsFlexRebate60
