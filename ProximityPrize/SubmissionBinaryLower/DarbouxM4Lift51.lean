import ProximityPrize.SubmissionBinaryLower.FourthRoofDet48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushRank51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube

theorem minor75 (S:ubh D) (i:I) (hi:2≤D.k i) (m:utl D i):
  (X-C (BinaryIRSProfile.domain i))^8∣S.Q2.comp (X^2):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let t0:=x^2
 let V:=X-C t0
 have der {e:ℕ} {P:K[X]} (d:(X-C x)^(2*e)∣P):
    (X-C x)^(2*e)∣P.derivative:=by
  obtain ⟨R,r⟩:=d
  rw[r,show 2*e=e*2 by omega,pow_mul,derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have b1:V^1∣D.Bsh y 1:=by
  apply (u03 (D.Bj 1) x 1).mp
  rw[←ulj]
  exact der m.1
 have b0:V^2∣D.Bsh y 0:=by
  apply (u03 _ x 2).mp
  have q:=der (e:=2) m.2
  change (X-C x)^4∣(D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0).derivative at q
  rw[derivative_add,derivative_add,derivative_mul,derivative_mul,ulj,ulj,ulj,
   ←map_pow,←map_pow,derivative_C,derivative_C] at q
  change (X-C x)^4∣(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2).comp (X^2)
  rw[add_comp,add_comp,mul_comp,mul_comp,C_comp,C_comp]
  convert q using 1
  ring
 have hloc0:=D.upQ i 0
 have hloc1:=D.upQ i 1
 have hloc2:=D.upQ i 2
 have ⟨⟨hp21,hc21,hu21⟩,⟨hp20,hc20,hu20⟩,⟨hp10,hc10,hu10⟩⟩:=S.uBGC x y
 have hmul_ord: ∀ {a b m:ℕ} {f g:K[X]},m≤a+b →
   V^a∣f→V^b∣g→V^m∣f*g:=fun hle hf hg=>
  (pow_dvd_pow V hle).trans (by rw[pow_add];exact mul_dvd_mul hf hg)
 have hh21:V^1∣S.M21:=by
  apply S.uAkT (x0:=x) (y0:=y)
  ·rw[hp21];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc2.2.1 b1) (hmul_ord (by norm_num<;>omega) hloc1.2.1 hloc2.2.2)
  ·rw[hc21];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc2.1 b1) (hmul_ord (by norm_num<;>omega) hloc1.1 hloc2.2.2)
  ·rw[hu21];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc2.1 hloc1.2.1) (hmul_ord (by norm_num<;>omega) hloc1.1 hloc2.2.1)
 have hh20:V^2∣S.M20sh y:=by
  apply S.uAkT (x0:=x) (y0:=y)
  ·rw[hp20];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc2.2.1 b0) (hmul_ord (by norm_num<;>omega) hloc0.2.1 hloc2.2.2)
  ·rw[hc20];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc2.1 b0) (hmul_ord (by norm_num<;>omega) hloc0.1 hloc2.2.2)
  ·rw[hu20];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc2.1 hloc0.2.1) (hmul_ord (by norm_num<;>omega) hloc0.1 hloc2.2.1)
 have hh10:V^3∣S.M10sh y:=by
  apply S.uAkT (x0:=x) (y0:=y)
  ·rw[hp10];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc1.2.1 b0) (hmul_ord (by norm_num<;>omega) hloc0.2.1 b1)
  ·rw[hc10];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc1.1 b0) (hmul_ord (by norm_num<;>omega) hloc0.1 b1)
  ·rw[hu10];exact dvd_add (hmul_ord (by norm_num<;>omega) hloc1.1 hloc0.2.1) (hmul_ord (by norm_num<;>omega) hloc0.1 hloc1.2.1)

 apply (u03 _ x 4).mpr
 rw[S.uAoh y]
 exact dvd_add (by simpa only[←sq] using hmul_ord (m:=4) (by decide) hh20 hh20)
   (hmul_ord (by decide) hh21 hh10)
namespace Twin
variable {s:ubh D} (f:Twin s)
include f
theorem m4Max75 (i:I) (hi:2≤D.k i) (m:utl D i) (d:ℕ)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  3*d≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  have b:l^(d*3)∣OpSite s f.κ:=by
   obtain ⟨A,u⟩:=div 2
   obtain ⟨B,v⟩:=div 1
   obtain ⟨C,w⟩:=div 0
   unfold OpSite
   rw[u,v,w]
   change _∣op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2))
   rw[show Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2)=l^d*(Ndom*(B*s.R^2+C*(delta s)^2)) by ring,
     ujV.u0w,pow_mul]
   exact dvd_mul_right _ _

  obtain ⟨ab,ac,bc⟩:=uuj s
  have hh:(f.p^2+f.q*f.r)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2,ab,ac,bc]
   unfold delta ubh.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  have eq:s.Q2.comp (X^2)=loc (ueL s)^4*loc (off s)^8*f.C0^2:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
   rw[←hh,f.ck];ring
  apply (le_rootMultiplicity_iff (mul_ne_zero f.en (pow_ne_zero _ f.cn))).mpr
  apply f.u8i (u:=8) x f.md _ (ujw i)
  rw[loc_split s,show 8+3*d=d*3+8 by omega,pow_add]
  convert dvd_mul_of_dvd_left (mul_dvd_mul b (minor75 s i hi m)) (loc (low D)^8) using 1
  rw[f.oe,eq];ring
end Twin

namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
section
private theorem uABT (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) ∧
  (R.eval x=δ.eval x*y→(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have mid1:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=lead
 obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=mid1
 obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
theorem peaks_E (f:Twin s):loc (peaks D)^3∣f.E:=by
 let S:=s
 let κ:=f.κ
 have hκ:=f.mh
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=ueL S
 let H:=Ndom*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 let w (i:I):=(if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=recv47 D i
  have md:=ujA.ul2 (D:=D) i
  by_cases three:3≤ D.k i
  ·have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.utB i)
   have dd:=uABT a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (uif _) (ujw i) ad
    ((pow_dvd_pow _ (by omega:2≤2*D.k i-3)).trans md)
    ((pow_dvd_pow _ (by omega:4≤2*D.k i-1)).trans rb)
   by_cases good:i∈G
   ·simp only[w,if_pos good,if_pos three]
    exact dd.2 (uvu S (Finset.mem_filter.mp good).1)
   ·simp only[w,if_neg good,if_pos three]
    exact dd.1
  by_cases good:i∈G
  ·obtain ⟨on,high⟩:=Finset.mem_filter.mp good
   have bd:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans md
   simp only[w,if_pos good,if_neg three]
   exact u42 a b c δ S.R Ndom κ hκ (uif _)
    (BinaryIRSProfile.domain i) (D.y i) (ujw i) (uvu S on)
    (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans rb)
  ·simp[w,good,three]
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc G)^4*(loc (peaks D))^3:=by
  have gfil:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[← Finset.prod_filter,← Finset.prod_filter,gfil,Finset.prod_pow,Finset.prod_pow]
  rfl
 apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (udS G))).mp
 change _∣loc (ueL s)^4*f.E
 rw[←f.oe,←he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 exact dv
theorem peaks_C (f:Twin s):loc (peaks D)^8∣f.C0^2:=by
 obtain ⟨ab,ac,bc⟩:=uuj s
 have hh:(f.p^2+f.q*f.r)^2=(delta s)^2*s.Q2.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2,ab,ac,bc]
  unfold delta ubh.Q2
  rw[add_comp,mul_comp,pow_comp]
  ring
 obtain ⟨R,e⟩:=peaks_Q s
 rw[f.ck,e] at hh
 refine ⟨R,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero
  (mul_ne_zero (uiH s) (pow_ne_zero 2 (udS (ueL s))))
  (pow_ne_zero 4 (udS (off s)))))
 rw[←mul_pow,hh]
 ring
theorem peaks_both (f:Twin s):loc (peaks D)^11∣f.E*f.C0^2:=
 by rw[show (11:ℕ)=3+8 by decide,pow_add];exact mul_dvd_mul (peaks_E f) (peaks_C f)
end
section
open ucD.uc3
theorem uCTT (g:K[X]) (A:Finset I) (hn:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0):
  IsCoprime g (loc A):=by
 apply IsCoprime.prod_right
 intro i hi
 let x:=BinaryIRSProfile.domain i
 have n:g.eval x≠0:=hn i hi
 refine ⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹*(g /ₘ (X-C x)),?_⟩
 have e:=modByMonic_add_div g (X-C x)
 rw[modByMonic_X_sub_C_eq_C_eval] at e
 change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g /ₘ (X-C x))*(X-C x)=1
 calc
  _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
  _=1:=by rw[←map_mul,inv_mul_cancel₀ n,map_one]
end
section
def base (a b c:K[X]):=(a*c).derivative^2+(a*b).derivative*(b*c).derivative
def mix (a b c l m n:K[X]):=(a*l+c*n)^2+(a*m+b*n)*(b*l+c*m)
theorem base_pow (t h A B F:K[X]):
  base (t^4*(h*A)) (t^2*(h*B)) (h*F) =
  t^8*h^4*base A B F:=by
 have law (v W:K[X]):(v^2*W).derivative=v^2*W.derivative:=
  by rw[derivative_mul,uc9,zero_mul,zero_add]
 unfold base
 rw[show t^4*(h*A)*(h*F)=(t^2*h)^2*(A*F) by ring,
   show t^4*(h*A)*(t^2*(h*B))=(t^3*h)^2*(A*B) by ring,
   show t^2*(h*B)*(h*F)=(t*h)^2*(B*F) by ring,law,law,law]
 ring
theorem mix_pow (t h A B F l m n:K[X]):
  mix (t^4*(h*A)) (t^2*(h*B)) (h*F) l (t*m) (t^3*n) =
   t^6*h^2*mix A B F (t*l) m n:=by
 unfold mix
 ring
theorem jet (s:ubh D) (i j:Fin 3):
  (D.gj i*D.gj j).derivative*s.R=delta s*(D.gj i*Mi D j+D.gj j*Mi D i):=by
 have u:=uk2 s i
 have v:=uk2 s j
 rw[derivative_mul] at u v
 rw[derivative_mul]
 unfold delta Mi
 linear_combination D.gj i*v+D.gj j*u-CharTwo.two_eq_zero (R:=K[X])*D.gj i*D.gj j*s.R.derivative
def cap (s:ubh D) (f:Twin s):=loc (ueL s)^2*loc (off s)^4*f.C0
theorem flat_cap (f:Twin s) (fc:f.C0.derivative=0):
  (cap s f).derivative=0:=by
 simp only[cap,derivative_mul,uc9,ufG,fc,mul_zero,
  zero_mul,zero_add]
theorem base_wit (f:Twin s):base (D.gj 2) (D.gj 1) (D.gj 0)=(delta s)^2*(cap s f)^2:=by
 rw[base,←f.p2,←f.q2,←f.r2,←mul_pow,←add_pow_char _ _ 2,f.ck]
 unfold cap
 ring
theorem mix_wit (f:Twin s):
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)=s.R^2*(cap s f)^2:=by
 have e:base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
  unfold base mix
  rw[add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   jet s 2 0,jet s 2 1,jet s 1 0]
  ring
 apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
 rw[←e,base_wit]
 ring
end
section
open ucD.uc3
theorem clear_high (tp:uh7 D t):
  IsCoprime t (loc (ugY D)):=
 uCTT t _ (fun i hi=>tp.clear i (Finset.mem_filter.mp hi).2)
theorem clear_peak (a:K[X]) (cp:IsCoprime a (loc (ugY D))):
  IsCoprime a (loc (peaks D)):=by
 apply cp.of_isCoprime_of_dvd_right
 rw[←pow_one (loc (peaks D))]
 apply umV
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2≤3)
  (Finset.mem_filter.mp hi).2⟩)
theorem site_low (f:Twin s) (fc:f.C0.derivative=0):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
   +D.gj 0*base (D.gj 2) (D.gj 1) (D.gj 0))) =
   (loc (ueL s)^8*loc (off s)^8)*(f.E*f.C0^2):=by
 have hh:hasseDeriv 2 ((cap s f)^2)=0:=by rw[ulk,flat_cap f fc,zero_pow (by decide:2≠0)]
 rw[mix_wit f,base_wit f,←mul_assoc (D.gj 1) (s.R^2),←mul_assoc (D.gj 0) ((delta s)^2),
   ←add_mul,←mul_assoc Ndom,mul_comm _ ((cap s f)^2),
   ukk _ _ _ _ (uc9 _) hh]
 change (cap s f)^2*OpSite s f.κ=_
 rw[f.oe]
 unfold cap
 ring
end
section
theorem uw3 {A B H:K[X]} (tn:t≠0) (cp:IsCoprime t H)
  (pa:t^2∣(t*H*A).derivative) (pb:t^2∣(t*H*B).derivative):t∣(A*B).derivative:=by
 apply cp.dvd_of_dvd_mul_left
 apply (mul_dvd_mul_iff_left tn).mp
 rw[←pow_two,show t*(H*(A*B).derivative) =
   B*(t*H*A).derivative+A*(t*H*B).derivative by
  simp only[derivative_mul]
  linear_combination -(t.derivative*H+t*H.derivative)*A*B*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)
theorem uA2b {A B F H:K[X]} (tn:t≠0) (cp:IsCoprime t H)
  (pa:t^2∣(t*H*A).derivative) (pb:t^2∣(t*H*B).derivative) (pc:t^2∣(t*H*F).derivative):
  t^2∣base A B F:=by
 exact dvd_add (pow_dvd_pow_of_dvd (uw3 tn cp pa pc) 2)
  (by rw[pow_two];exact mul_dvd_mul (uw3 tn cp pa pb) (uw3 tn cp pb pc))
theorem uAhc {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
  (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
  t^2∣A*mix A B F (t*l) m n:=by
 obtain ⟨U,pu⟩:=pm
 obtain ⟨V,pv⟩:=pn
 obtain ⟨Z₀,hz⟩:=pz
 have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
 have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
 have num:H^2*(A*mix A B F (t*l) m n)=A*mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
 have cy:IsCoprime (t^2) (H^2):=cp.pow_left.pow_right
 apply cy.dvd_of_dvd_mul_left
 rw[num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
  t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
  show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
 refine ⟨A*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
  Z₀*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
 linear_combination t*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U))*hz +
  A*F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])
theorem uCQ7 {A H J:K[X]} (κ:K[X]) (tn:t≠0) (cp:IsCoprime t H)
  (pa:t^2∣(t*H*A).derivative) (pj:t^2∣A*J):t^2∣op A κ J:=by
 obtain ⟨W,hw⟩:=pa
 obtain ⟨Z₀,hz⟩:=pj
 have h2:=congrArg (fun x:K[X]=>x^2) hw
 simp only[derivative_mul,add_pow_char _ _ 2,mul_pow] at h2
 have sq:L κ (t^2)=t.derivative^2:=by rw[L,ulk,uc9,mul_zero,add_zero]
 have cy:IsCoprime (t^2) (H^2):=cp.pow_left.pow_right
 apply cy.dvd_of_dvd_mul_left
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
 rw[udK.Square.op_L47,hz,udK.u4F,sq,uc9,zero_mul,add_zero]
 refine ⟨H^2*A*L κ Z₀+J*W^2+A*H.derivative^2*Z₀,?_⟩
 linear_combination J*h2-A*(t.derivative^2*H^2+t^2*H.derivative^2)*hz-
  t^4*A*H.derivative^2*Z₀*CharTwo.two_eq_zero (R:=K[X])
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ucD ucD.N47 ucD.uc3
open ucH.Push
theorem uBAv (ct:ChartNative47 D) (i:I) (k:D.k i=3):
  (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 have b:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  by_contra! h
  have a:residue (sh D i)=0:=by
   rw[shMap,u2q,urd,h.2]
   simp
  apply ct.fr i a
  rw[sfMap,u2q,urd,h.1]
  simp
 exact (ujA.u2c i k b).2.2.2
/-- The residual quartic needs just three orders at the marked direction.
The simple locator contributes the fourth order required by the operator. -/
def uAcr (D:ubN) (i:I) (d:ℕ):Prop:=
  (X-C (BinaryIRSProfile.domain i))^(d+1)∣D.gj 1 ∧
  (X-C (BinaryIRSProfile.domain i))^(d+3)∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
namespace Twin
theorem uD2b (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (flat:δ.derivative=0) (dom:M.eval x=0)
  (mid:(X-C x)^2∣b) (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  X-C x∣op a κ (M*(b*R^2+c*δ^2)):=by
 let l:=X-C x
 have lod:l∣M:=dvd_iff_isRoot.mpr dom
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h3:l^3∣J:=by
  rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one]
  exact mul_dvd_mul lod (dvd_add (dvd_mul_of_dvd_left mid _)
   (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide:(2:ℕ)≤4)).trans root) _))
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw[add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw[derivative_mul,flat,uc9];ring
  rw[eq,op_add,ukk a κ _ _ (uc9 _) (by rw[ulk,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 obtain ⟨W,hz⟩:=h3
 rw[←e,hz,show l^3*W=l^2*(l*W) by ring,op,unR,ulk,
  uc9,derivative_mul (f:=l^2),uc9]
 apply dvd_iff_isRoot.mpr
 simp[IsRoot,l]
theorem uCWa (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (flat:δ.derivative=0) (dom:M.eval x=0)
  (mid:(X-C x)^3∣b*(R+δ*C y)^2) (root:(X-C x)^3∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^4∣op a κ (M*(b*R^2+c*δ^2)):=by
 let l:=X-C x
 have lod:l∣M:=dvd_iff_isRoot.mpr dom
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h3:l^4∣J:=by
  rw[show (4:ℕ)=1+3 by decide,pow_add,pow_one]
  exact mul_dvd_mul lod (dvd_add mid
   (dvd_mul_of_dvd_left root _))
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw[add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw[derivative_mul,flat,uc9];ring
  rw[eq,op_add,ukk a κ _ _ (uc9 _) (by rw[ulk,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 rw[←e]
 exact uAVy _ _ _ _ h3
variable {s:ubh D} (f:Twin s)
include f
theorem paid51 (i:I) (n:ℕ)
  (div:(X-C (BinaryIRSProfile.domain i))^n∣f.E*f.C0^2):
  n≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=
 (le_rootMultiplicity_iff (mul_ne_zero f.en (pow_ne_zero _ f.cn))).mpr div
theorem uAiN (i:I) (hi:2≤ D.k i) (m:utl D i)
  (lead:(X-C (BinaryIRSProfile.domain i))∣D.gj 2):
  3≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  have xn:Ndom.eval x=0:=ujw i
  have dw:(delta s).derivative=0:=by rw[←f.dd,uc9]
  have b:=uBP7 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
   x (D.y i) f.mh dw xn lead m.1 m.2
  refine f.paid51 i 3 (dvd_mul_of_dvd_left (f.u8i (u:=4) x f.md ?_ xn) _)
  rw[loc_split s,mul_pow,mul_assoc,←f.oe]
  by_cases good:i∈planeIndices s
  ·exact dvd_mul_of_dvd_right (b.2 (uvu s good)) _
  have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
  rw[pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right od _) _) b.1
theorem m4Tall (i:I) (d:ℕ)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  3*d≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)+4:=by
  by_cases dd:3*d≤4
  ·omega
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  have b:l^(d*3)∣OpSite s f.κ:=by
   obtain ⟨A,u⟩:=div 2
   obtain ⟨B,v⟩:=div 1
   obtain ⟨C,w⟩:=div 0
   unfold OpSite
   rw[u,v,w]
   change _∣op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2))
   rw[show Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2)=l^d*(Ndom*(B*s.R^2+C*(delta s)^2)) by ring,
     ujV.u0w,pow_mul]
   exact dvd_mul_right _ _
  have u:3*d-4≤(f.E*f.C0^2).rootMultiplicity x:=by
   refine f.paid51 i _ (dvd_mul_of_dvd_left (f.u8i (u:=4) x f.md ?_ (ujw i)) _)
   rw[loc_split s,mul_pow,mul_assoc,←f.oe,show 4+(3*d-4)=d*3 by omega]
   exact dvd_mul_of_dvd_right b _
  exact Nat.sub_le_iff_le_add.mp u
theorem uBkN (i:I) (hi:2≤D.k i) (d:ℕ) (deep:uAcr D i d)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  3*d≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  let l:=X-C x
  obtain ⟨A,u⟩:=div 2
  obtain ⟨B,v⟩:=div 1
  obtain ⟨D₀,w⟩:=div 0
  have b:OpSite s f.κ=l^(3*d)*op A f.κ (Ndom*(B*s.R^2+D₀*(delta s)^2)):=by
   unfold OpSite
   rw[u,v,w]
   change op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*D₀*(delta s)^2))=_
   rw[show Ndom*(l^d*B*s.R^2+l^d*D₀*(delta s)^2)=l^d*(Ndom*(B*s.R^2+D₀*(delta s)^2)) by ring,
     ujV.u0w,mul_comm 3 d,pow_mul]
  refine f.paid51 i _ (dvd_mul_of_dvd_left (f.u8i (u:=4) x f.md ?_ (ujw i)) _)
  rw[loc_split s,mul_pow,mul_assoc,←f.oe,b,pow_add]
  by_cases good:i∈planeIndices s
  case neg=>
   have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right od _) _) (dvd_mul_right _ _)
  rw[mul_comm (l^4)]
  refine dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl ?_) _
  have dw:(delta s).derivative=0:=by rw[←f.dd,uc9]
  refine uCWa A B D₀ (delta s) s.R Ndom f.κ x y f.mh dw (ujw i) ?_ ?_
  ·have m:l^1∣B:=by
    apply (mul_dvd_mul_iff_left (pow_ne_zero d (X_sub_C_ne_zero x))).mp
    rw[←pow_add,←v]
    exact deep.1
   have val:s.R.eval x=(delta s).eval x*y:=uvu s good
   have n:l∣s.R+delta s*C y:=dvd_iff_isRoot.mpr (by
    rw[IsRoot,eval_add,eval_mul,eval_C,val,CharTwo.add_self_eq_zero])
   rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one]
   rw[pow_one] at m
   exact mul_dvd_mul m (pow_dvd_pow_of_dvd n _)
  apply (mul_dvd_mul_iff_left (pow_ne_zero d (X_sub_C_ne_zero x))).mp
  rw[←pow_add,mul_add,mul_add,←mul_assoc,←mul_assoc _ B,←u,←v,←w]
  exact deep.2
