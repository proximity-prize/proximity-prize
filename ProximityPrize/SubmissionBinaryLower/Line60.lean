import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.UnitRate72
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.FlexMount60
import ProximityPrize.SubmissionBinaryLower.BlendRecover60
import ProximityPrize.SubmissionBinaryLower.FieldGate60
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
noncomputable def dwT (t n m v b u z i a J τ hG:ℝ):ℝ:=
 31*u+68*i-(136)*z+(27/2)*hG-(7139/100)*b+
  (5)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+2*a+5*hG)-5*J)+
  28*v+(135/2)*m-(135/2)*J
noncomputable def dwS (t n m v b u z i a J τ tags hG:ℝ):ℝ:=
 17*u+55*i-(927/200)*z+(33/2)*hG-(3027/200)*b+
  (113/25)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+5*hG)-5*J)+
  (2403/100)*v+337/20*m-337/20*J-51/2000*tags+min 0 (tags+n+u+z-τ)



end ProximityPrize.SubmissionBinaryLower.ubQ.ub2

section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}

variable {H f:L[X][X]} [Fintype I] [Infinite L] [Nonempty I]
theorem eCd {d w b:ℕ} (dp:3≤d) (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:bAL h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (aln:KO H 4 P Q p w) (cl:bzr P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (eq14:e=14):
  umF h B e P Q a p 0≤15*(d:ℝ):=by
 subst e
 have hp:0<d:=by omega
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<ad6 a p 0 1 i:=by unfold ad6;omega
 have pm (i:I):p i≤ad6 a p 0 1 i:=by unfold ad6 aoi;omega
 have zf:=(cvB (p:=p) (c:=3*d+1) v fac pr fixed unit hp (by omega)).fxc (D:=d) (extra:=1)
  pos pm aln (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show avW a d i+d≤a i by have:=eq i;omega)) (pay i))
  cl (ue3 14) (by unfold ue3;split_ifs<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,sharp,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((avW a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (UT 14) n
 rw[mul_add,show 6*(UT 14/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*UT 14*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 rcases show d=3∨d=4∨5≤d by omega with rfl|rfl|EV
 ·have h:=paid (UT 14/Fintype.card I) (92/25)
  rw[dz] at h
  norm_num[UT,ue3] at h hr ⊢
  linarith only[h,ar,hr,tu,hz,rn]
 ·have h:=paid (UT 14/Fintype.card I) (117/25)
  rw[dz] at h
  norm_num[UT,ue3] at h hr ⊢
  linarith only[h,ar,hr,tu,hz,rn]
 have h:=paid (UT 14/Fintype.card I) d
 rw[dz] at h
 have dn:(0:ℝ)≤d:=by positivity
 have dr:=mul_le_mul_of_nonneg_left hr dn
 have dt:=mul_le_mul_of_nonneg_left tu dn
 have dm:(5:ℝ)≤d:=by exact_mod_cast EV
 norm_num[UT,ue3] at h ⊢
 linarith only[h,ar,hr,dr,dt,dm,rn]

theorem cBU (v:Wall h B e P Q a)
  (fac:h=C (X^2)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:bAL h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (aln:KO H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14):
  umF h B e P Q a p 0≤30:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<ad6 a p 0 1 i:=by unfold ad6;omega
 have pm (i:I):p i≤ad6 a p 0 1 i:=by unfold ad6 aoi;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((avW a 2 i:ℝ)+2):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have dz:=div_mul_cancel₀ (UT 14) n
 have bound0:aEi H B 4 14 P Q (avW a 2) (fun i=>avW a 2 i+7):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,_,vol,paid⟩:=
   (cvB (p:=p) (c:=7) v fac pr fixed unit (by decide) le_rfl).drU
    (V:=7) (c:=0) pos pm aln (fun _=>by simp) ⟨bn,bound0⟩
    (ue3 14) (by norm_num[ue3])
 have zf:=paid (UT 14/Fintype.card I) (251/75)
 rw[mul_add,show 6*(UT 14/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*2)=6*UT 14*2 by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 norm_num[UT,ue3] at zf hu vol ⊢
 linarith only[zf,ar,hz,ut,vol]

theorem mbg (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:bAL h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (aln:KO H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14)
  (kO:ℝ) (choose:18≤kO∨(15≤kO∧∃f:L[X][X],f.natDegree≤5∧
   (∀i,X^(a i)∣form f 5 (P i) (Q i))∧(KO f 5 P Q p 4∨KO H 4 P Q p 3))):
  umF h B e P Q a p 0≤kO:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<ad6 a p 0 1 i:=by unfold ad6;omega
 have pm (i:I):p i≤ad6 a p 0 1 i:=by unfold ad6 aoi;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((avW a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (UT 14) n
 have bound0:aEi H B 4 14 P Q (avW a 1) (fun i=>avW a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,joint78,vol,paid⟩:=
   (cvB (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).drU
    (V:=4) (c:=0) pos pm aln (fun _=>by simp) ⟨bn,bound0⟩
    (ue3 14) (by norm_num[ue3])
 have zf:=paid (UT 14/Fintype.card I) (176/75)
 rw[mul_add,show 6*(UT 14/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*UT 14 by rw[mul_assoc,d]]
 norm_num[UT,ue3] at zf hu vol ⊢
 rcases choose with h|⟨h,f,fd,pay,ord⟩
 ·linarith only[zf,ar,hz,ut,vol,h]
 have both:=joint78 f fd (fun i=>by rw[←eq i];exact pay i) ord
  (fun i=>by unfold ad6 aoi;have:=eq i;omega)
 linarith only[zf,ar,hz,ut,vol,h,both]

end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew Ew.afk ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
include N in
theorem aNz.eCd [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:aNz h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (bIo P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (bn:d₀=2→B.map (evalRingHom 0)≠0) (hd:2≤d₀) (e14:e=14)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤15*(d₀:ℝ):=by
 have lo:0<d₀:=by omega
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,map_pow];exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
 have hs:=ce5 (dr6 src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  have fixed:bAL h B e P Q a:=by
   intro α
   obtain ⟨A,_,deg,pay⟩:=ctp N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov dv rk kh
   exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
  have unit:=fun i=>((paint lo).some.pt i).2.1
  rcases eq_or_lt_of_le hd with h2|h3
  ·subst d₀
   norm_num
   exact cBU v.toWall fac pr fixed unit v.room he (a4T red.hd v.hit hs) (bn rfl) e14
  obtain ⟨_,⟨cl⟩,_⟩:=((paint lo).some.eyc red).resolve_left (by intro h;omega)
  refine _root_.ProximityPrize.SubmissionBinaryLower.Gy.Push.eCd (f:=f) (by omega) v.toWall fac pr fixed unit v.room he (a4T red.hd v.hit hs) cl fd fp ?_ e14
  intro i
  have qe:=unit i
  have yf:high 0 (y i):=aGk qe (by rw[ye i];exact high.basic _)
  apply bzY (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=bh9 (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 obtain ⟨T,te,no⟩:=hs
 have tr:KO h 4 P Q p (4+d₀):=by
  apply a4T v.hd v.hit
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d₀+1=d₀+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 have pos:(2:ℝ)≤d₀:=by exact_mod_cast hd
 refine cN1 (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.room he (by split <;> linarith only[pos]) (.inr (.inr (by linarith only[pos])))
 intro _
 simp only[b0f,pow_zero,map_one,one_mul]
 exact ctp N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh

include N in
theorem aNz.gaE [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:aNz h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (bIo P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (bn:B.map (evalRingHom 0)≠0) (eq:d₀=1) (e14:e=14)
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (kO:ℝ) (choose:18≤kO∨(15≤kO∧(¬Oi (f.comp (C (C x)+X)) 5∨
    ¬Oi (h.comp (C (C x)+X)) 5))):
  umF h B e P Q a p g≤kO:=by
 have lim:14≤kO:=by rcases choose with h|⟨h,_⟩<;>linarith only[h]
 subst d₀
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,pow_one];exact dvd_mul_right _ _
 have hs:=ce5 (dr6 src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  have paidf (i:I):X^(a i)∣form f 5 (P i) (Q i):=by
   have qe:=((paint (by decide)).some.pt i).2.1
   have yf:high 0 (y i):=aGk qe (by rw[ye i];exact high.basic _)
   apply bzY (v.qn i) (ye i) fd
   rw[slo i]
   have paid:=bh9 (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
   have pp:=paid.mul (usU N yf).1
   exact pp
  refine mbg v.toWall fac pr ?_ (fun i=>((paint (by decide)).some.pt i).2.1)
   v.room he (a4T red.hd v.hit hs) bn e14 kO (choose.imp_right
    (fun c=>⟨c.1,f,fd,paidf,hVb fd red.hd v.hit fac c.2⟩))
  intro α
  obtain ⟨A,_,deg,pay⟩:=ctp N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov dv rk kh
  exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
 obtain ⟨T,te,no⟩:=hs
 have tr:KO h 4 P Q p (4+1):=by
  apply a4T v.hd v.hit
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+1+1=1+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine cN1 (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.room he (by split <;> linarith only[lim]) (.inr (.inr (by linarith only[lim])))
 intro _
 simp only[b0f,pow_zero,map_one,one_mul]
 exact ctp N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
open DF (ais)
variable {s:pX D}
set_option maxHeartbeats 1700000
include NL in
private theorem fE4 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j) (eq:t.tier.e=14) (EV:3≤D.k j)
  (bn:(Push.RG W₀ t.tier.J A (some (DJ j))).map (evalRingHom 0)≠0):
  t.avo (some (DJ j))≤18:=by
  apply (t.u7b _).trans
  let F:=Push.RG W₀ t.tier.J A (some (DJ j))
  change F.map (evalRingHom 0)≠0 at bn
  rw[t.cab j hj]
  letI:Nonempty (↥t.KT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (DJ j)
  have b:=t.dsb NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=aSB b.hn
  have p:=t.fxI NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.cpp (DJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=fxW (D:=D) (ix:=ix) j hj

  have ed:d≤1:=by
   rw[←dsW t.ct j (by have:=t.cap j;omega)]
   exact (le_rootMultiplicity_iff D.GV).mpr (b95 j fac 2)
  rcases show d=0∨d=1 by omega with rfl|d1
  ·have z:=b.fxM NL t.tier.high fac pr p (u5q j) b0 h0
    (natDegree_map_le.trans t.ct.fc) (by omega) rk y ye True (by simp) (by omega) sl recov
   refine z.trans ?_
   norm_num[eq,ax5,bY1]
   split<;>norm_num
  exact b.gaE NL t.tier.high fac pr p (u5q j) bn d1 eq
    (natDegree_map_le.trans t.ct.fc) rk y ye sl recov 18 (.inl le_rfl)

include NL in
theorem mbl (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j):
  t.avo (some (DJ j))≤
   aq5 t.tier.e*(if j∈ac7 D then (1:ℝ) else 0)+
   ais t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    (if t.tier.e=14 then 28 else 37)*(if 3≤ D.k j then 1 else 0):=by

  have one:=t.fxS NL clear f j hj
  by_cases eq:t.tier.e=14
  case neg=>simp only[if_neg eq] at one ⊢;exact (t.u7b _).trans one
  by_cases EV:3≤D.k j
  case neg=>simp only[if_neg EV,mul_zero] at one ⊢;exact (t.u7b _).trans one
  simp only[if_pos eq,if_pos EV,mul_one] at one ⊢
  let F:=Push.RG W₀ t.tier.J A (some (DJ j))
  by_cases bn:F.map (evalRingHom 0)≠0
  case neg=>
   have n:F.coeff 14≠0:=by
    unfold F
    rw[bdf]
    exact ay3 (t.cqr eq) _ _
   have k:0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k
   have evenClass77:2≤(F.coeff 14).rootMultiplicity 0:=by
    obtain ⟨R,hr⟩:=t.square77 eq
    have sq:∃S:L[X],F.coeff 14=S^2:=by
     unfold F
     rw[bdf,hr]
     exact ⟨Xd (DJ j) R,map_pow (Xd (DJ j)) R 2⟩
    obtain ⟨S,hS⟩:=sq
    rw[hS,pow_two] at n k ⊢
    rw[rootMultiplicity_mul n] at k ⊢
    omega
   have m2:(2:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast evenClass77
   rw[avo,urT,if_pos eq]
   unfold F at m2
   linarith only[one,m2]
  have hq:11≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=f.aRk j 11
    ((pow_dvd_pow_of_dvd (atn j (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,EV⟩)) _).trans (uhr.bsk f))
  have lo:(11:ℝ)≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast hq
  have pos:=mul_nonneg (u80 t.tier.high) (show 0≤(if j∈ac7 D then (1:ℝ) else 0) by split<;>norm_num)
  have nu:0≤ais t.tier.e:=by unfold ais;split_ifs<;>norm_num
  exact ((t.fE4 NL clear f j hj eq EV bn).trans (show (18:ℝ)≤28 by norm_num)).trans
    (le_add_of_nonneg_left (add_nonneg pos (mul_nonneg nu (sub_nonneg.mpr lo))))

private theorem hWD {f:BiPoly L} (x:L) (fd:f.natDegree≤5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬Oi (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  have le:F.natDegree≤5:=natDegree_map_le.trans fd
  apply lt_of_le_of_ne le
  intro a
  have c:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from a,coeff_map,coe_evalRingHom] at c
  exact c fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  ·have h:=ht 0 j (by omega)
   rw[coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,Polynomial.map_comp,Polynomial.map_add,
     map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,add_sub_cancel,add_sub_cancel_left,comp_X,zero_comp,
   show C x+(X-C x)=X by ring] using h
include NL in
private theorem dth (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j)
  (small:utl D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):
  t.uk6 (some (DJ j))≤5:=by
  obtain ⟨m,one⟩:=small
  letI:Nonempty (↥t.KT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (DJ j)
  have b:=t.dsb NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=aSB b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.eiO j hj m ((dvd_pow_self _ nz).trans (b95 j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[←fac] at pr
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.cpp (DJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(dsY (D:=D) (ix:=ix) j).mpr m
  have q:=b.ceC NL t.tier.high pr (hWc (ix:=ix) f j hj m one) (u5q j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
  rw [t.cab j hj];exact q.trans (by split <;> norm_num)

include NL in
private theorem iCw (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (fc:f.C0.derivative=0) (j:I) (hj:2≤ D.k j) (eq:t.tier.e=14):
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.avo (some (DJ j))≤(5:ℝ)*((q:ℝ)-11*(if 3≤D.k j then 1 else 0))+
    28*(if 3≤D.k j then 1 else 0):=by
  intro q
  have ng:=t.u7b (some (DJ j))
  let F:=Push.RG W₀ t.tier.J A (some (DJ j))
  have aeP (bn:¬F.map (evalRingHom 0)≠0):
    t.avo (some (DJ j))+9≤t.uk6 (some (DJ j)):=by
   have n:F.coeff 14≠0:=by
    unfold F
    rw[bdf]
    exact ay3 (t.cqr eq) _ _
   have k':0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k'
   have even77:2≤(F.coeff 14).rootMultiplicity 0:=by
    obtain ⟨R,hr⟩:=t.square77 eq
    have sq:∃S:L[X],F.coeff 14=S^2:=by
     unfold F
     rw[bdf,hr]
     exact ⟨Xd (DJ j) R,map_pow (Xd (DJ j)) R 2⟩
    obtain ⟨S,hS⟩:=sq
    rw[hS,pow_two] at n k' ⊢
    rw[rootMultiplicity_mul n] at k' ⊢
    omega
   have m2:(2:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast even77
   rw[avo,urT,if_pos eq]
   unfold F at m2
   linarith only[m2]
  have nn:0≤(q:ℝ):=Nat.cast_nonneg _
  by_cases small:utl D j∧q≤2
  ·have kO:=t.dth NL clear f j hj small
   have pk:¬3≤D.k j:=by
    intro pk
    have m:11≤q:=f.aRk j 11
     ((pow_dvd_pow_of_dvd (atn j (uhr.aAh D) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.bsk f))
    omega
   have mn:1≤q:=by
    refine f.aRk j 1 ?_
    rw[pow_one]
    by_cases os:j∈off s
    ·exact dvd_mul_of_dvd_left ((atn _ _ os).trans (DF.acG.acd.afC.u1a.bPO f)) _
    have inc:j∈b9Z s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,small.1⟩
    exact (atn _ _ inc).trans f.cpI
   have mr:(1:ℝ)≤q:=by exact_mod_cast mn
   rw[if_neg pk]
   linarith only[kO,mr,ng]
  letI:Nonempty (↥t.KT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (DJ j)
  have b:=t.dsb NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=aSB b.hn
  have p:=t.fxI NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.cpp (DJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=fxW (D:=D) (ix:=ix) j hj
  have fp:0<d→((D.f0.map μ).map (Xd (DJ j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (Xd (DJ j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (tU (DJ j) 0 p)=(p.map (Xd (DJ j))).map (evalRingHom 0):=by
    rw[tU,bGf,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (DJ j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have exactOrd:¬3≤D.k j→¬Oi (TK.sf D j) 5∨¬Oi (TK.sh D j) 5:=by
   intro no
   exact (t.ct.two j (by omega)).2.2.2.2
  unfold TK.sf TK.sh at exactOrd
  rw[tU,tU,bGf] at exactOrd
  have third:d=3→¬Oi (((D.f0.map μ).map (Xd (DJ j))).comp (C (C (ι (D.y j)))+X)) 5:=by
   intro eq
   refine hWD (f:=(D.f0.map μ).map (Xd (DJ j))) _ (natDegree_map_le.trans t.ct.fc) (fp (by omega)) ?_
   have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
    (pow_dvd_pow _ (by omega:2≤d)).trans (b95 j fac 2)
   have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
    obtain ⟨A,eq⟩:=h
    rw[eq,derivative_mul,RA,zero_mul,zero_add]
    exact dvd_mul_right _ _
   have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
   rw[coeff_map,coeff_map,h5,←coeff_zero_eq_eval_zero]
   exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
  have kO:=b.fxM NL t.tier.high fac pr p (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye (3≤D.k j) exactOrd third sl recov
  simp only[dsY] at kO
  simp only[dsF,uxO] at kO
  have fe:t.uk6 (some (DJ j))≤(if 0<d then aq5 t.tier.e else 0)+
    (if utl D j then ax5 t.tier.e d (3≤D.k j) (cpK D j d) else 0):=by
   rw[t.cab j hj]
   refine kO.trans ?_
   unfold bY1 cpK
   split_ifs <;> linarith
  clear kO
  by_cases pk:3≤D.k j
  ·rw[if_pos pk]
   have m:11≤q:=f.aRk j 11
    ((pow_dvd_pow_of_dvd (atn j (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.bsk f))
   have mr:(11:ℝ)≤q:=by exact_mod_cast m
   by_cases bn:F.map (evalRingHom 0)≠0
   ·have xp:=t.fE4 NL clear f j hj eq pk bn
    linarith only[mr,xp]
   have one:d≤1:=by
    rw[←dsW t.ct j (by have:=t.cap j;omega)]
    exact (le_rootMultiplicity_iff D.GV).mpr (b95 j fac 2)
   rcases show d=0∨d=1 by omega with rfl|rfl <;>
    norm_num[eq,pk,ax5,aq5] at fe ⊢ <;>split_ifs at fe <;>linarith only[fe,mr,aeP bn]
  rw[if_neg pk]
  norm_num only[mul_zero,sub_zero,add_zero]
  by_cases marks:utl D j
  case neg=>
   norm_num[eq,aq5,marks] at fe
   linarith only[fe,ng,nn]
  have three:3≤q:=by by_contra! lt;exact small ⟨marks,by omega⟩
  have qr:(3:ℝ)≤q:=by exact_mod_cast three
  have qd:3*d≤q:=f.dDl j hj marks d (b95 j fac)
  have qdr:3*(d:ℝ)≤q:=by exact_mod_cast qd
  rcases show d=0∨d=1∨2≤d by omega with rfl|rfl|hd
  ·by_cases sm:q≤3
   ·rw[pow_zero,map_one,one_mul] at fac
    rw[←fac] at pr
    obtain ⟨b2,h4⟩:=(dsY (D:=D) (ix:=ix) j).mpr marks
    have xp:=b.ceC NL t.tier.high pr (jdQ (ix:=ix) f j fc pr hj marks sm) (u5q j)
      b2 h4 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
    rw[←t.cab j hj] at xp
    norm_num[eq] at xp
    linarith only[ng,qr,xp]
   have four:(4:ℝ)≤q:=by exact_mod_cast (by omega:4≤q)
   norm_num[eq,aq5,marks,ax5] at fe
   linarith only[fe,ng,four]
  ·by_cases bn:F.map (evalRingHom 0)≠0
   ·have xp:=b.gaE NL t.tier.high fac pr p (u5q j) bn rfl eq
     (natDegree_map_le.trans t.ct.fc) rk y ye sl recov (15) (.inr ⟨le_rfl,exactOrd pk⟩)
    rw[←t.cab j hj] at xp
    linarith only[ng,qr,xp]
   norm_num[eq,aq5,marks,ax5,pk] at fe
   linarith only[fe,qr,aeP bn]
  by_cases bn:d=2→F.map (evalRingHom 0)≠0
  ·have xp:=b.eCd NL t.tier.high fac pr p (u5q j) bn hd eq
    (natDegree_map_le.trans t.ct.fc) (fp (by omega)) rk y ye sl recov
   rw[←t.cab j hj] at xp
   linarith only[ng,qdr,xp]
  push Not at bn
  obtain ⟨rfl,bn⟩:=bn
  norm_num[eq,aq5,marks,ax5,pk] at fe
  have six:(6:ℝ)≤q:=by exact_mod_cast (by omega:6≤q)
  split_ifs at fe <;>linarith only[fe,six,aeP (not_ne_iff.mpr bn)]

theorem hV7:
  (∑x∈(MA t.W).filter (fun x=>token D x=1),t.avo x)=
  ∑i∈ugY D,t.avo (some (DJ i)):=by
  rw[Finset.sum_filter,ugi.b1j t.inc _ (by simp[token])
   (fun x n=>by simp[token,bOJ D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (DJ i))=1)=ugY D:=by
   ext i
   simp only[token,a8Y,a6p,ugY,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem l2E (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0) (f:DF s):
  (∑x∈(MA t.W).filter (fun x=>token D x=1),t.avo x)≤
  aq5 t.tier.e*((ac7 D).card:ℝ)+DF.ais t.tier.e*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.tier.e=14 then 28 else 37)*D.n3:=by
  rw[t.hV7]
  have b:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.mbl NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,dyH,←Nat.cast_sum] at b
  have p:=fTf (ugY D) (ac7 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (u80 t.tier.high)) le_rfl) le_rfl)
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section UnitFlexFarSite60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:aZq D T r U ℓ t.P t.Q)
open ugW
/-- Away from the anchor divisor the aF8 factor does not vanish. -/
theorem u3y (ur:U∣r^98000) {x:L} (rx:(μ r).eval x≠0):ordK(x,U)=0:=by
  apply rootMultiplicity_eq_zero
  intro u
  have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
  rw[map_pow,eval_pow] at k
  exact pow_ne_zero _ rx k

/- The common OY yields simultaneous aed for all surviving KT.
Its extra bmp valuation comes from a single divisor of T. -/
include NL sd in
private theorem en9
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
  t.avo (some x)≤((if t.tier.e=14 then ((-136):ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(if t.tier.e=14 then (27/2:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+(if t.tier.e=14 then (5:ℝ) else if t.tier.e=13 then 113/25 else ais t.tier.e)*ordK(x,m.q):=by
  have z:token D (some x)=0:=by have := dz6 D (some x);omega
  have ml:arA D T x=0:=by
   by_cases ongrid:∃j:I,DJ j=x
   case neg=>exact u7v D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[u0n,bdc,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,a8Y,a6p,if_pos k]
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
  let p:=anH t.P t.Q (target D) (arA D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,anH,ml,ite_self]
  have n:0< Fintype.card (↥t.KT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,kO⟩:=t.frame.hSi n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:=m.finite t.ct tp aux x hx div
  obtain ⟨G,dG,dgc,fac81,formT⟩:=sd.valT
  have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
  have gd:rootMultiplicity x G≤ordK(x,T):=(le_rootMultiplicity_iff gn).mpr
    ((pow_rootMultiplicity_dvd G x).trans dG)
  have va (i:↥t.KT):agb W₀ H₀ 4 h₀ t.P t.Q (some x) i=
    4*ordK(x,T)+rootMultiplicity x G:=by
   rw[agb,up,dn,aIo _ t.frame.hc (t.frame.sheet.pd i),bhQ (t.frame.fn i)]
   obtain ⟨C₀,M,cp,cm,eq⟩:=formT i
   exact hUi x tx cp cm (t.frame.fn i) eq
  let N:ℝ:=Fintype.card (↥t.KT)
  let a':=agb W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=aDV W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,T)+rootMultiplicity x G):=by
   simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.KT):(ordK(x,T):ℝ)≤k i j:=by
   apply hzj t.P t.Q _ W₀ x _ sd.detT
   intro l
   rw[aoi,va l]
   omega
  have ke:N*N*ordK(x,T)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  by_cases he:t.tier.e=14
  ·obtain ⟨c',dv,rate⟩:=t.frame.lKo n he (some x) (ordK(x,T)) (rootMultiplicity x G)
     (t.hXP NL he (some x)) p px va ke
   have ch':=m.finite t.ct tp aux x hx dv
   rw[ux,mul_zero,zero_add] at ch'
   let alW:=urT t.tier.e (RG W₀ t.tier.J A (some x))
   let M:=aoi (agb W₀ H₀ 4 h₀ t.P t.Q (some x)) (p (some x)) (ald W₀ t.tier.G a (some x))
   have fr:=t.frame
   rw[he] at fr
   have mc (i:↥t.KT):M i=3*(4*ordK(x,T)+rootMultiplicity x G)+2*ald W₀ t.tier.G a (some x):=by
    unfold M aoi
    rw[va,px]
    simp
   have alt:=drO.nzh x NL fr (natDegree_map_le.trans D.uj0) (t.tier.actual14 he) gn tx
     t.eq n sd.bNB t.clean dG fac81 va M mc kl
   have bound:=rate (ordK(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast ch') gd alW (dia _ _) (by
    unfold alW urT
    rw[he,if_pos rfl,div_mul_cancel₀ _ (by norm_num:(500/2317:ℝ)≠0)]
    exact alt)
   unfold alW at bound
   unfold avo uk6
   simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,z,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[aDV,px] at bound
   have drop (a b : ↥t.KT → ℕ) (u : ℕ) : ad6 a b u 0 = aoi a b u := by
    funext i
    simp [ad6]
   simp [he,ais,drop] at bound ⊢
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg:rootMultiplicity x G≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg':(rootMultiplicity x G:ℝ)≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
   simp only[coe_mapRingHom] at hg'
   linarith only[bound,hg']
  refine (t.u7b _).trans ?_
  simp only[if_neg he,zero_mul,add_zero]
  have pay:=dGP t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke kO
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+(if t.tier.e=13 then 10 else 19)*api (μ T) (some x)+
    (if t.tier.e=13 then 33/2 else if t.tier.e=14 then 14 else 12)*rootMultiplicity x G-
    (if t.tier.e=13 then 3027/200 else 44)*ordK(x,T)≤(if t.tier.e=13 then (-927/200) else 3)*(ordK(x,T):ℝ)+(if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))+ (if t.tier.e=13 then (113/25:ℝ) else ais t.tier.e)*ordK(x,m.q):=by
   rw[show api (μ T) (some x)=ordK(x,T) from rfl]
   rw[ux,mul_zero,zero_add] at ch
   have hc:3*(c:ℝ)≤3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast ch
   have hg:(rootMultiplicity x G:ℝ)≤ordK(x,T):=by exact_mod_cast gd
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg1:rootMultiplicity x G≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg2:(rootMultiplicity x G:ℝ)≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg1
   unfold ais
   split_ifs <;> linarith only[hc,hg,hg2,Nat.cast_nonneg (α:=ℝ) (ordK(x,T)),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  unfold uk6
  simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,aDV,px] at pay
  exact pay.trans e

include NL sd in
theorem gaM
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
  t.avo (some x)≤((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+ais t.tier.e*ordK(x,m.q):=by
  have kO:=t.en9 NL sd m tp aux x hx tx ux
  by_cases he:t.tier.e=14
  ·norm_num[he,ais] at kO ⊢
   linarith only[kO]
  by_cases h:t.tier.e=13
  ·norm_num[h,ais] at kO ⊢
   linarith only[kO,Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  simpa only[if_neg he,if_neg h] using kO

include NL sd in
theorem k4i
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.avo (some x)≤(if x∈aA2 D then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+ais t.tier.e*ordK(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.dsC NL sd rn rt aux x h
   have nn:0≤(if x∈aA2 D then uiI t.tier.e else 0):=by
    unfold uiI;split_ifs <;>norm_num
   have nn':0≤ais t.tier.e*ordK(x,m.q):=by unfold ais;split_ifs<;>positivity
   have nn68:0≤(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
   have rebateR79:((if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40):ℝ)*ordK(x,r)≤
     ((if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7139/100 else 40):ℝ)*ordK(x,r):=by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    split_ifs <;>norm_num
   linarith only[z,nn,nn',nn68,rebateR79]
  have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
  have uz:=u3y ur h
  by_cases tx:(μ T).eval x=0
  ·have z:=t.gaM NL sd m tp aux x hx tx uz
   have nn:0≤(if x∈aA2 D then uiI t.tier.e else 0):=by
    unfold uiI;split_ifs <;>norm_num
   rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
   exact z.trans (le_add_of_nonneg_left nn)
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  have p:=t.hJ9 NL m tp rn aux x hx 0 (.inl rfl)
  simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
  have nn68:0≤(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
  linarith only[p,nn68]
theorem fxH:
 (∑x∈MA t.W,t.avI x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.avI (some x):=by
 rw[MA,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   show t.avI none=0 by simp[avI,aCv],zero_add,Finset.sum_filter]
 refine Finset.sum_congr rfl fun x _=>?_
 split
 ·rfl
 rename_i eq
 have z:token D (some x)=1:=not_not.mp eq
 have n:aCv D (some x)≠1:=by
  by_cases h:∃i,DJ i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[token,a8Y,a6p] at z
   rw[aCv,u2K]
   split_ifs at z ⊢<;>omega
  rw[aCv,u7T D h];omega
 simp[avI,n]
def aGl (x:Option L):ℝ:=if t.tier.e=14 then t.avI x else 0
theorem hVY:
 (∑x∈MA t.W,t.aGl x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.aGl (some x):=by
 by_cases e:t.tier.e=14
 ·simpa only [aGl,if_pos e] using t.fxH
 simp[aGl,e]
include NL sd in
theorem lOZ
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.avo (some x)+t.aGl (some x)≤(if x∈aA2 D then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+ais t.tier.e*ordK(x,m.q)):=by
  have kO:=t.k4i NL sd m tp rn ur rt aux x hx
  by_cases he:t.tier.e=14
  case neg=>simpa only[aGl,if_neg he,add_zero] using kO
  by_cases h:T=1∧aCv D (some x)=1
  case neg=>simpa only[aGl,avI,if_pos he,if_neg h,add_zero] using kO
  by_cases gp:0<ald W₀ t.tier.G a (some x)
  case neg=>simpa only[aGl,avI,if_pos he,if_pos h,if_neg gp,add_zero] using kO
  rw[aGl,if_pos he,avI,if_pos h,if_pos gp]
  have on:∃i,DJ i=x:=by
    by_contra off
    have e:=h.2
    simp [aCv,u7T D off] at e
  have rx:(μ r).eval x≠0:=fun eq=>t.cxE sd x eq on
  have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
  have zero:arA D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[aCv,u2K] at e
    rw[u0n,bdc]
    split_ifs at e ⊢<;>omega
  have tx0:api (μ T) (some x)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.ejF NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
    (.inr he) tx0 gp x rfl h.2
  have bd:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at bd
  have bound:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[show api (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  have nn:0≤(if x∈aA2 D then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),tz,u3y ur rx]
  have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  rw[he] at nn
  norm_num[he,ais,uc2] at p ⊢
  simp only[coe_mapRingHom] at ng bound
  linarith only[p,nn,bound,ng,Nat.cast_nonneg (α:=ℝ) d]

/-- Every root of T is cqk.  This equality allows the coefficient
of its degree to be negative in the global estimate. -/
theorem eb8 (tp:uh7 D T):
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,T))=T.natDegree:=by
  have inc:(μ T).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have tx:(μ T).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   refine Finset.mem_filter.mpr ⟨by simp only[W,Finset.mem_union];tauto,?_⟩
   by_cases ongrid:∃j:I,DJ j=x
   case neg=>rw[token,bOJ D ongrid];omega
   obtain ⟨j,rfl⟩:=ongrid
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   have aMR:¬2≤D.k j:=fun h=>tp.clear j h ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
   rw[token,a8Y,a6p,if_neg aMR];omega
  have z:=cTX _ (μ T) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
/-- aWw where T vanishes have already been ex6 by gaM. In counting
the low-site ail we keep only the complement of this set of GA. -/
private theorem iaM (D:kA) (T:K[X]) (S:Finset L):
    (S.filter (fun x=>x∈aA2 D ∧ (μ T).eval x≠0)).card+Df D T≤D.n1:=by
  let U:=Finset.univ.filter (fun j:I=>D.k j=1)
  let V:=U.filter (fun j=>T.eval (BinaryIRSProfile.domain j)=0)
  have e:V.card=Df D T:=by simp only[V,U,Finset.filter_filter,Df]
  have h:S.filter (fun x=>x∈aA2 D ∧ (μ T).eval x≠0)⊆(U\V).image DJ:=by
    intro x hx
    obtain ⟨_,mem,ne⟩:=Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
    refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro jR
    have y:=(Finset.mem_filter.mp jR).2
    apply ne
    change eval (ι (BinaryIRSProfile.domain i)) (T.map ι)=0
    rw[eval_map_apply,y,map_zero]
  have c:=(Finset.card_le_card h).trans Finset.card_image_le
  rw[← e]
  have hz:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
  unfold n1
  have ue:U.card=(Finset.univ.filter fun j:I=>D.k j=1).card:=rfl
  rw[←ue]
  omega
include NL sd in
theorem hUW
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.avo (some x)+t.aGl (some x)≤(if x∈aA2 D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+ais t.tier.e*ordK(x,m.q)):=by
  by_cases tx:(μ T).eval x=0
  ·have notr:(μ r).eval x≠0:=by
     intro rx
     have co:=rt.map μ
     obtain ⟨a,b,h⟩:=co
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro e;rw[e,map_one,eval_one] at tx;exact one_ne_zero tx
   have uz:=u3y ur notr
   have p:=t.gaM NL sd m tp aux x hx tx uz
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,aGl,avI,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
    uz,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add]
   exact p
  simpa only[tx,ne_eq,not_false_eq_true,and_true] using
    t.lOZ NL sd m tp rn ur rt aux x hx
include NL sd in
private theorem iCp
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (e:t.tier.e=14):
  t.avo (some x)+t.aGl (some x)≤(if x∈aA2 D ∧ (μ T).eval x≠0 then (135:ℝ)/2 else 0)+
   (31*(ordK(x,U):ℝ)-(136)*ordK(x,T)+(27/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))-
    (7139/100)*ordK(x,r)+(5)*ordK(x,m.q)):=by
  have ln:0≤(if x∈aA2 D ∧ (μ T).eval x≠0 then (135:ℝ)/2 else 0):=by split <;>norm_num
  by_cases tx:(μ T).eval x=0
  ·have notr:(μ r).eval x≠0:=by
     intro rx
     obtain ⟨a,b,h⟩:=rt.map μ
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro z;rw[z,map_one,eval_one] at tx;exact one_ne_zero tx
   have p:=t.en9 NL sd m tp aux x hx tx (u3y ur notr)
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,aGl,avI,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
    u3y ur notr,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add,e,if_pos rfl] at p ⊢
   norm_num at p
   simp only[coe_mapRingHom]
   linarith only[p]
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  by_cases rx:(μ r).eval x=0
  ·have kO:=t.dsC NL sd rn rt aux x rx
   have off:=t.cxE sd x rx
   have hz:t.aGl (some x)=0:=by simp[aGl,avI,aCv,u7T D off]
   simp only[e,if_pos rfl,if_false,if_true,tz,Nat.cast_zero,mul_zero,sub_zero] at kO
   norm_num at kO
   rw[hz,add_zero,tz,Nat.cast_zero,mul_zero,sub_zero]
   simp only[coe_mapRingHom] at ln ⊢
   linarith only[kO,ln]
  have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
  have uz:ordK(x,U)=0:=u3y ur rx
  have tt:api (μ T) (some x)=0:=tz
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,sub_zero,zero_add]
  have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  by_cases li:x∈aA2 D
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp li
   have jl:D.k j=1:=(Finset.mem_filter.mp hj).2
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
    rw[eval_map_apply] at tx
    exact ((_root_.map_ne_zero_iff ι ι.injective).mp tx)
   obtain ⟨d,div,kO⟩:=t.hV5 NL j jl cl 0 (.inl rfl)
   have fin:=m.finite t.ct tp aux (DJ j) hx div
   rw[uz,tz] at fin
   have qd:3*(d:ℝ)≤ordK(DJ j,m.q):=by exact_mod_cast (by omega:3*d≤ordK(DJ j,m.q))
   have hz:t.aGl (some (DJ j))=0:=by simp[aGl,avI,aCv,u2K,jl]
   have fn:DJ j∈aA2 D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
   rw[hz,add_zero,if_pos ⟨fn,tx⟩]
   norm_num[e,uiI] at kO
   have pay:=t.u7b (some (DJ j))
   linarith only[kO,pay,qd,ng]
  have zero:∀y,some x=some y→arA D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases on:∃j:I,DJ j=x
   case neg=>exact u7v D T on
   obtain ⟨j,rfl⟩:=on
   rw[u0n,bdc,if_neg]
   rintro (k|⟨ll,_⟩)
   ·apply hx
    rw[token,a8Y,a6p,if_pos k]
   exact li (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ll⟩,rfl⟩)
  by_cases h:T=1∧aCv D (some x)=1∧0<ald W₀ t.tier.G a (some x)
  ·obtain ⟨T1,one,gp⟩:=h
   obtain ⟨d,div,kO⟩:=t.ejF NL (some x) hx zero (.inr e) tt gp x rfl one
   have fin:=m.finite t.ct tp aux x hx div
   rw[uz,tz] at fin
   have qd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
   rw[if_neg (fun hx=>li hx.1),zero_add]
   rw[aGl,if_pos e,avI,if_pos ⟨T1,one⟩,if_pos gp]
   simp only[uc2,e]
   have t0:api (T.map ι) (some x)=0:=tt
   norm_num[e,t0,Fintype.card_coe] at kO ⊢
   simp only[coe_mapRingHom] at qd ng ⊢
   linarith only[kO,qd,ng]
  have hz:t.aGl (some x)=0:=by
   unfold aGl avI
   rw[if_pos e]
   by_cases hj:T=1∧aCv D (some x)=1
   ·rw[if_pos hj,if_neg (fun gp=>h ⟨hj.1,hj.2,gp⟩)]
   rw[if_neg hj]
  obtain ⟨d,div,kO⟩:=t.dsI NL (some x) hx zero
  have fin:=m.finite t.ct tp aux x hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[hz,add_zero,if_neg (fun hx=>li hx.1),zero_add]
  have t0:api (T.map ι) (some x)=0:=tt
  norm_num[e,t0] at kO
  linarith only[kO,qd,ng,Nat.cast_nonneg (α:=ℝ) d]

include NL sd in
theorem lOY
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.avo (some x))+(∑x∈S,t.aGl (some x))≤uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(Df D T:ℝ) else 0)+
   (if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*U.natDegree+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+ais t.tier.e*(C₁:ℝ) ∧
   b03 D T r U+C₁+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.hUW NL sd m tp rn ur rt aux x (no x hx))
   have b:(∑x∈S₁,if x∈aA2 D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)≤uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(Df D T:ℝ) else 0):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=iaM D T S₁
    have ee:(((S₁.filter (fun x=>x∈aA2 D ∧ (μ T).eval x≠0)).card:ℝ)+(Df D T:ℝ))≤D.n1:=by exact_mod_cast e
    by_cases he:t.tier.e=14
    ·rw[he,if_pos rfl,show uiI 14=135/2 by norm_num[uiI]]
     linarith only[ee,Nat.cast_nonneg (α:=ℝ) (Df D T)]
    simp only[if_neg he,sub_zero]
    exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ee)
      (by unfold uiI;split_ifs<;>norm_num)
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast aGI.cQL S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.UD sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.eb8 tp
   split_ifs at a b ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.aiz S₁ no) _).trans m.deg.le
theorem l2Z (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (kO:x≤uiI k*n-(if k=14 then 62*(j:ℝ) else 0)+(if k=13 then 17 else if k=14 then 31 else 55/2)*u+((if k=14 then ((-211/2):ℝ) else if k=13 then (-927/200) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 3027/200 else if k=14 then 7071/100 else 40)*b+ais k*(q:ℝ))
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+ais k*(l:ℝ)≤(if k=13 then 17 else if k=14 then 31 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*ais k*i+((if k=14 then ((-211/2):ℝ) else if k=13 then (-927/200) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 3027/200 else if k=14 then 7071/100 else 40)*b+
  ais k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(if k=14 then 62*(j:ℝ) else 0):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  unfold ais at kO ⊢
  split_ifs at kO sky ⊢<;> (try omega) <;>linarith only[kO,sky,r',rSky']
include NL sd in
theorem meF
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  ((∑x∈(MA t.W).filter (fun x=>¬token D x=1),t.avo x)+(∑x∈MA t.W,t.aGl x))+
   ais t.tier.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*ais t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
   ais t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(Df D T:ℝ) else 0):=by
  obtain ⟨m⟩:=cvv f fc tp LS t.ct nodes rn un ur rt cp d
  obtain ⟨q,kO,fin⟩:=t.lOY NL sd m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.dsI NL none (by rw[token];omega) (by simp)
  rw[show api (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=cNn f H M t.ct dv
  rw[t.hWi,t.hVY,add_assoc (t.avo none)]
  exact l2Z U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (Df D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ t.tier.e kO fin sky u
include NL sd in
theorem lK0
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈MA t.W,t.avo x)+(∑x∈MA t.W,t.aGl x)
   ≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*ais t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
   ais t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+
   aq5 t.tier.e*(ac7 D).card+(if t.tier.e=14 then 28 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(Df D T:ℝ) else 0):=by
  have a:=t.meF NL sd f fc tp LS nodes rn un ur rt cp d H M aux
  have b:=t.l2E NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=MA t.W)
    (fun x=>token D x=1) (t.avo)
  linarith only[a,b,c]
include NL sd in
private theorem iCt
  (e:t.tier.e=14)
  (f:DF s) (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S₁,t.avo (some x))+(∑x∈S₁,t.aGl (some x))≤
   (135:ℝ)/2*D.n1-(135/2)*(Df D T:ℝ)+31*U.natDegree-(136)*T.natDegree+
   (27/2)*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7139/100)*r.natDegree+
   (5)*(C₁:ℝ)+0 ∧
  b03 D T r U+C₁+(∑j∈ugY D,rootMultiplicity (BinaryIRSProfile.domain j) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.iCp NL sd m tp rn ur rt aux x (no x hx) e)
   have b:(∑x∈S₁,if x∈aA2 D∧(μ T).eval x≠0 then (135:ℝ)/2 else 0)≤
    (135:ℝ)/2*D.n1-(135/2)*(Df D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have d:(((S₁.filter (fun x=>x∈aA2 D ∧ (μ T).eval x≠0)).card:ℝ)+(Df D T:ℝ))≤D.n1:=by
     exact_mod_cast iaM D T S₁
    linarith only[d,Nat.cast_nonneg (α:=ℝ) (Df D T)]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast aGI.cQL S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.UD sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.eb8 tp
   linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.aiz S₁ no) _).trans m.deg.le

private theorem nuE (u b t i a h j f n e c g v q l:ℕ) (x y bonus:ℝ)
  (kO:x≤(135:ℝ)/2*n-(135/2)*(j:ℝ)+31*u-(136)*t+(27/2)*g-(7139/100)*b+(5)*q+bonus)
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(68:ℝ)/5*v)
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+(5:ℝ)*l≤31*(u:ℝ)+68*i-(136)*t+(27/2)*g-(7139/100)*b+
   (5)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+
   (135/2)*n-(135/2)*(j:ℝ)+bonus:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  linarith only[kO,sky,r',rSky']

include NL sd in
private theorem iCr (e:t.tier.e=14)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈MA t.W,t.avo x)+(∑x∈MA t.W,t.aGl x)≤
   31*(U.natDegree:ℝ)+68*ix-(136)*T.natDegree+(27/2)*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7139/100)*r.natDegree+
   (5)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+
   28*D.n3+(135/2)*D.n1-(135/2)*(Df D T:ℝ):=by
  obtain ⟨m⟩:=cvv f fc tp LS t.ct nodes rn un ur rt cp d
  obtain ⟨q,kO,fin⟩:=t.iCt NL sd e f m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.dsI NL none (by rw[token];omega) (by simp)
  rw[show api (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have sk:t.avo none≤(68:ℝ)/5*v:=by simpa [e] using sky
  let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  have u:=cNn f H M t.ct dv
  have pay:=nuE U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (Df D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ _ kO fin sk u
  have high:=Finset.sum_le_sum (s:=ugY D) fun j hj=>t.iCw NL clear f fc j (Finset.mem_filter.mp hj).2 e
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,dyH,←Nat.cast_sum] at high
  have total:=Finset.sum_filter_add_sum_filter_not (s:=MA t.W) (fun x=>token D x=1) t.avo
  rw[t.hV7,t.hWi] at total
  rw[t.hVY]
  linarith only[pay,high,total]


end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
open ubi Ew Od.SV
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]}
namespace aG5
theorem lji {v:ℕ} (pos:0< Fintype.card I)
  (lo:13≤ e) (hi:e≤15) (hd:g.natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (qu:∀i,(Q i).eval 0≠0)
  (fn:∀i,form g 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v) ∣form B e (P i) (Q i))
  (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(UT e/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant g B 4 e)-3*(UT e/n)^2*(∑i,∑j,kernel P Q M i j)≤ -1:=by
  intro n a M
  have re:aCt g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
   ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
    fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
  have cap (i:I):3*a i+2*v+0*0≤ M i:=by simp[M,aoi]
  have data:aiO g B 4 e P Q a (azl a (fun _=>0) (2*v) 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have fr (hv:0<2*v):B.map (evalRingHom 0)≠0∧aEi g B 4 e P Q a (azl a (fun _=>0) (2*v) 0):=by
   refine ⟨vp (by omega),?_⟩
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*a j+azl a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold azl;omega]
   exact raw j
  have sh:aHz P Q (fun _=>0) 3:=
   ⟨∅,by simp,fun _=>0,fun _ h=>False.elim (Nat.zero_ne_one h),fun _ _ h=>False.elim (Nat.zero_ne_one h)⟩
  have q:=data.mK4 (fun _=>by simp) sh re.aln (V:=2*v) (c:=0) (fun i=>rfl) fr
    hd hn low top qu 0 (UT e/n) (by norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have w:=glF (n:=n) (OT:=0) (z:=UT e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
    (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) 0 (le_refl _) (.inl ⟨rfl,rfl⟩) lo hi (2*v) 0
    (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
    (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
  simp only[Nat.cast_zero,mul_zero,add_zero] at w
  have wp:0≤(if e=13 ∧ (if e=13 then (24:ℝ) else 28) =19 then 8 else if e=14 ∧ (if e=13 then (24:ℝ) else 28)=68/5 ∧ True then 8 else 0)*(v:ℝ):=by split_ifs<;>positivity
  linarith only[w,wp]
end aG5
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem jmh (pos:0< Fintype.card I) (lo:13≤ e) (hi:e≤15) (x:Option L)
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
   form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (low:((RG w H h x).coeff 4).eval 0=0) (top:((RG w J B x).coeff e).eval 0=0)
  (prim:(RG w H h x).map (evalRingHom 0)≠0)
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  let n:ℝ:=Fintype.card I
  6*(UT e/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
   aSx w H J e h B x-3*(UT e/n)^2*(∑i,∑j,aDV w G H g h P Q p x i j)≤ -1:=by
  have n:=aUL f.btC.gn w H x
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
  unfold aDV
  rw[pe]
  exact aG5.lji pos lo hi hd bd rn prim (f.bPQ x)
    (fun i=>ay3 (f.sheet.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial ubi
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem mMd {h f B g:BiPoly L} (j:anM h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤13)
  (ad:g.natDegree=0) (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b):
  h.coeff 4∣B.coeff 13:=by
  obtain ⟨b,_,hy⟩:=mid
  have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
    obtain ⟨a,e⟩:=j.bPr
    unfold J51 at e
    refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*ayn h+f*KN h.derivative),?_⟩
    linear_combination e
  rw[hy] at dv
  let p:=g^2*(f^2*C b)
  have dp:p.natDegree≤10:=by
    calc
     _≤(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
     _≤2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
       rw[natDegree_pow]
       exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
     _≤10:=by rw[ad,natDegree_C];omega
  let z:=B.derivative+p
  have zd:z.natDegree≤12:=by
    exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
  have d:h.coeff 4∣z.coeff 12:=by
   rcases lt_or_eq_of_le zd with less|eq
   ·rw[coeff_eq_zero_of_natDegree_lt less];exact dvd_zero _
   change h∣z at dv
   rw[←hd,←eq]
   change h.leadingCoeff∣z.leadingCoeff
   obtain ⟨q,hq⟩:=dv
   rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
  have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
  unfold z at d
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
    coeff_derivative,←Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
  exact d
end ProximityPrize.SubmissionBinaryLower.Gy
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
theorem egf {A a:BiPoly K} {V:Finset RatK}
  (t:ah3 D T ix b dL (a.map μ) (A.map μ)) (f:DF s)
  (recov:aCE d D.f1 D.f0 A a 1300 V) (he:t.tier.e=13):
  μ (D.gj 2)∣(A.map μ).coeff 13:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.tier.gd
  have bd:A.natDegree≤13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.tier.bd.trans he.le)
  have fd:D.f0.natDegree≤5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
  have h:=mMd recov.LS D.uhq fd bd ad (f9Y f)
  rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2] at h
  rw[coeff_map]
  exact map_dvd μ h
include NL in
theorem hVg (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (x:L) (off:¬∃i,DJ i=x) (tx:(μ T).eval x≠0)
  (vx:(μ (D.gj 2)).eval x=0)
  (pr:(RG W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
  t.uk6 (some x)≤ -1:=by
  have tok:token D (some x)=0:=by rw[token,bOJ D off]
  let p:=anH t.P t.Q (target D) (arA D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,anH,u7v D T off,ite_self]
  have n:0< Fintype.card (↥t.KT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  have qu (i:↥t.KT):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,XA⟩:=t.clean i
   have rn: R.eval x≠0:=by
    refine (cal XA x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have low:((RG W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
    rw[Push.RG,coeff_map,hh]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact vx
  have top:((RG W₀ t.tier.J A (some x)).coeff t.tier.e).eval 0=0:=by
    rw[Push.RG,coeff_map,he]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
  have pay:=t.frame.jmh n t.tier.low t.tier.high (some x)
   (by
    intro i
    have w:=t.raw NL (some x) i
    rw[show api (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
    exact w) qu low top pr p px
  unfold uk6
  simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,tok,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[aDV,px] at pay
  exact pay
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSite60

section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace aG5
-- surcharge70 applies only to the unmarked-site estimate.
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem ezg [Fintype I] [Infinite L] (pos:0< Fintype.card I)
  (he:e=13) (tt:t=0) (z:ℝ) (ze:z=UT e) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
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
 ≤314/25*(c:ℝ):=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=aSB bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:aCt h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,bNC G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[bNC]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.aY0 m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have h:6*(z/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*(z/n)*(∑i,(a i:ℝ))-6*z*c+2*z*V:=by rw[te];field_simp;ring
  rw[h] at q
  subst e t z
  norm_num [UT,uhc] at q cost sum ⊢
  rcases sp with sp|sp
  ·have av:(v:ℝ)=0:=by exact_mod_cast sp
   linarith only[av,q,cost,sum,Nat.cast_nonneg (α:=ℝ) V]
  have ar:(r:ℝ)=0:=by exact_mod_cast sp
  linarith only[ar,q,cost,sum,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,Nat.cast_nonneg (α:=ℝ) k]
end
end aG5
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem ezg [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=UT e)
  (he:e=13) (x:Option L) (T:L[X]) (tt:api T x=0)
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
   X^(2*api T x)*form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣RG w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
   aSx w H J e h B x-3*(z/n)^2*(∑i,∑j,aDV w G H g h P Q p x i j)
    ≤314/25*(c:ℝ):=by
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
  exact aG5.ezg (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=RG w J B x) (v:=ald w G g x) (t:=api T x) pos he tt z ze hd bd rn pr (f.bPQ x)
   (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x) fn raw
end Frame
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
section UnitFlexFarSum60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
def u8V (D:kA) (r T:K[X]):Finset L:=
 (μ (D.gj 2)).roots.toFinset.filter fun x=>((¬∃i,DJ i=x)∨(∃i,DJ i=x∧D.k i=1))∧(μ r).eval x≠0∧(μ T).eval x≠0
theorem hWk (un:U≠0) (tn:T≠0) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  (denominator (D.gj 2)).natDegree≤(u8V D r T).card+
    ((ac7 D).card+D.n0)+U.natDegree+T.natDegree:=by
  let O:=(μ (D.gj 2)).roots.toFinset
  let L₀:=Finset.univ.filter fun i:I=>D.k i=0
  let G:=((ac7 D) ∪ L₀).image DJ
  have upper:G.card≤(ac7 D).card+D.n0:=by
   unfold G n0
   exact Finset.card_image_le.trans (Finset.card_union_le (ac7 D) L₀)
  have mass:(denominator (D.gj 2)).natDegree≤O.card:=by
   rw[unq ι (D.gj 2) D.GV O (Finset.Subset.refl _)]
   exact (Finset.sum_le_sum (fun x (_:x∈O)=>show ((D.gj 2).map ι).rootMultiplicity x%2≤1 by omega)).trans (by simp)
  have sub:O⊆u8V D r T∪G∪(μ U).roots.toFinset∪(μ T).roots.toFinset:=by
   intro x hx
   by_cases tx:(μ T).eval x=0
   ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr tn)).mpr tx))
   apply Finset.mem_union_left
   by_cases rx:(μ r).eval x=0
   ·obtain ⟨V,eq,cp⟩:=aux
    have vg:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have nv:(μ V).eval x≠0:=by
     intro hv
     obtain ⟨m,n,e⟩:=cp.map μ
     have g:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,hv,mul_zero,add_zero,eval_one] at g
     exact zero_ne_one g
    rw[eq,map_mul,eval_mul] at vg
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr un)).mpr ((mul_eq_zero.mp vg).resolve_right nv)))
   apply Finset.mem_union_left
   by_cases st:∃i,DJ i=x
   case neg=>exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inl st,rx,tx⟩)
   obtain ⟨i,rfl⟩:=st
   by_cases low:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inr ⟨i,rfl,low⟩,rx,tx⟩)
   apply Finset.mem_union_right
   refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
   have q:((D.gj 2).map ι).eval (DJ i)=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
   rw[DJ,eval_map_apply] at q
   have h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=((_root_.map_eq_zero_iff ι (ι).injective).mp q)
   simp only[L₀,ac7,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,h,and_true,true_and]
   omega
  have roots (p:K[X]):(μ p).roots.toFinset.card≤p.natDegree:=
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[coe_mapRingHom,natDegree_map]))
  refine mass.trans ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (roots T))))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left upper _)) (roots U))
theorem hWl (r:K[X]):
  u8V D r T⊆t.W.filter (fun x=>¬token D (some x)=1):=by
  intro x hx
  obtain ⟨m,off,_⟩:=Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨t.lZX m,?_⟩
  rcases off with off|⟨i,rfl,lo⟩
  ·rw[token,bOJ D off];omega
  rw[token,a8Y,a6p,if_neg (by omega:¬2≤D.k i)]
  omega
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:aZq D T r U ℓ t.P t.Q)
include NL in
theorem dzj (he:t.tier.e=13) (x:Option L) (hx:¬token D x=1) (tt:api (μ T) x=0)
  (zero:∀y,x=some y→ arA D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ x∧t.uk6 x≤314/25*(c:ℝ):=by
  have tx:token D x=0:=by have:=dz6 D x;omega
  let p:=anH t.P t.Q (target D) (arA D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,anH,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.KT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,kO⟩:=t.frame.ezg n rfl he x (μ T) tt (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold uk6
  simp only[←show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[aDV,px] at kO
  exact kO
include NL in
theorem leG
  (he:t.tier.e=13) (ur:U∣r^98000) {f:DF s} (m:aGI f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:arA D T x=0):
  t.uk6 (some x)+(ordK(x,m.q):ℝ)/3≤
   ais t.tier.e*ordK(x,m.q):=by
  obtain ⟨d,dv,p⟩:=t.dzj NL he (some x) hx (rootMultiplicity_eq_zero tx) (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
  have b:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  norm_num[he,ais] at bd p ⊢
  linarith only[bd,p,Nat.cast_nonneg (α:=ℝ) d]

include NL in
theorem imB
  (he:t.tier.e=13) (ur:U∣r^98000) {f:DF s} (m:aGI f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:arA D T x=0) (gp:0<ald W₀ t.tier.G a (some x)) (one:bdU D x=1):
  t.uk6 (some x)+(23)/(Fintype.card (↥t.KT):ℝ)*(∑i,(bF6 (agb W₀ H₀ 4 h₀ t.P t.Q (some x)) (anH t.P t.Q (target D) (bdU D) (some x)) i:ℝ))+(ordK(x,m.q):ℝ)/3≤
   ais t.tier.e*ordK(x,m.q):=by
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.ejF NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
  have b:=m.finite t.ct tp aux x hx dv
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[t.chg he,show api (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  norm_num[he,ais] at bd p ⊢
  linarith only[bd,p]

include NL in
private theorem iqF
  (he:t.tier.e=13) (ur:U∣r^98000) {f:DF s} (m:aGI f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:arA D T x=0):
  t.uk6 (some x)+(ordK(x,m.q):ℝ)/3≤
   (113/25:ℝ)*ordK(x,m.q):=by
  obtain ⟨d,dv,p⟩:=t.dzj NL he (some x) hx (rootMultiplicity_eq_zero tx) (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
  have b:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  norm_num[he,ais] at bd p ⊢
  linarith only[bd,p]

include NL in
private theorem ibx
  (he:t.tier.e=13) (ur:U∣r^98000) {f:DF s} (m:aGI f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:arA D T x=0) (gp:0<ald W₀ t.tier.G a (some x)) (one:bdU D x=1):
  t.uk6 (some x)+(23)/(Fintype.card (↥t.KT):ℝ)*(∑i,(bF6 (agb W₀ H₀ 4 h₀ t.P t.Q (some x)) (anH t.P t.Q (target D) (bdU D) (some x)) i:ℝ))≤
   (113/25:ℝ)*ordK(x,m.q):=by
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.ejF NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
  have b:=m.finite t.ct tp aux x hx dv
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[t.chg he,show api (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  norm_num[he,ais] at bd p ⊢
  linarith only[bd,p,Nat.cast_nonneg (α:=ℝ) d]

open ugW (aum)
private theorem ntm {f:DF s} (fc:f.C0.derivative=0) (j:I)
    (hb:(D.gj 1).eval (BinaryIRSProfile.domain j)≠0):
    f.E.eval (BinaryIRSProfile.domain j)=0:=by
  let B:=D.gj 1*f.E
  let L₁:=loc (low D)^2
  have n:L₁≠0:=pow_ne_zero _ (Ox _)
  have e:B*L₁=jF*(f.m*f.E):=by
    unfold B L₁
    rw[←mul_assoc,←f.mm]
    ring
  have ed:=congrArg Polynomial.derivative e
  rw[derivative_mul,show L₁.derivative=0 from RA _,derivative_mul (f:=jF),
     f.gyC fc,mul_zero,add_zero,mul_zero,add_zero] at ed
  have h:B*jF.derivative=B.derivative*jF:=by
    apply mul_right_cancel₀ n
    rw[mul_right_comm B,mul_right_comm B.derivative,e,ed]
    ring
  have u:=congrArg (fun P:K[X]=>P.eval (BinaryIRSProfile.domain j)) h
  rw[f.md,eval_mul,eval_C] at u
  have z : (B.derivative*jF).eval (BinaryIRSProfile.domain j) = 0 := by rw[eval_mul,ujw,mul_zero]
  rw[z] at u
  have p:B.eval (BinaryIRSProfile.domain j)=0:=(mul_eq_zero.mp u).resolve_right f.mn
  rw[show B=D.gj 1*f.E from rfl,eval_mul] at p
  exact (mul_eq_zero.mp p).resolve_left hb

private theorem nrx (A B F M N O:K[X]) (x y:K)
    (hb:B.eval x=0)
    (h:(X-C x)^2∣A*C y^4+B*C y^2+F)
    (e:(((A.derivative*C y^4+B.derivative*C y^2+F.derivative)*C y)+
       (O*C y^4+N*C y^2+M)).eval x=0):
    (uhr.base A B F).eval x=0 ∧ (uhr.mix A B F M N O).eval x=0:=by
  have v:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:2≠0)).trans h)
  have w:X-C x∣(A*C y^4+B*C y^2+F).derivative:=by
    obtain ⟨P,k⟩:=h
    rw[k,derivative_mul,RA,zero_mul,zero_add]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide:2≠0)) _
  rw[derivative_add,derivative_add,derivative_mul,derivative_mul,ufG,RA,
    mul_zero,mul_zero,add_zero,add_zero] at w
  have d:=dvd_iff_isRoot.mp w
  rw[Polynomial.IsRoot.def] at d
  rw[eval_add,eval_mul,d,zero_mul,zero_add] at e
  simp only[Polynomial.IsRoot.def,eval_add,eval_mul,eval_pow,eval_C,hb,zero_mul,add_zero] at v d e
  have v':= (eq_neg_of_add_eq_zero_right v).trans (CharTwo.neg_eq _)
  have d':= (eq_neg_of_add_eq_zero_right d).trans (CharTwo.neg_eq _)
  have e':= (eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  simp only[uhr.base,uhr.mix,derivative_mul,eval_add,eval_mul,eval_pow,hb,v',d',e',
    zero_mul,mul_zero,zero_add,add_zero]
  constructor
  ·rw[show A.derivative.eval x*(A.eval x*y^4)+A.eval x*(A.derivative.eval x*y^4+B.derivative.eval x*y^2)=
        A.eval x*B.derivative.eval x*y^2 by
       linear_combination CharTwo.two_eq_zero (R:=K)*A.derivative.eval x*A.eval x*y^4]
   convert CharTwo.add_self_eq_zero ((A.eval x*B.derivative.eval x*y^2)^2) using 1
   ring
  ·rw[show A.eval x*(O.eval x*y^4+N.eval x*y^2)+A.eval x*y^4*O.eval x=
        A.eval x*N.eval x*y^2 by
       linear_combination CharTwo.two_eq_zero (R:=K)*A.eval x*O.eval x*y^4]
   convert CharTwo.add_self_eq_zero ((A.eval x*N.eval x*y^2)^2) using 1
   ring

private theorem m5Z {f:DF s} (fc:f.C0.derivative=0)
    (j:I) (kj:D.k j=1) (hx:¬token D (some (DJ j))=1)
    (hot:(D.gj 2).eval (BinaryIRSProfile.domain j)=0 ∨
     (X-C (BinaryIRSProfile.domain j))^2∣D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0):
    1≤ordK(DJ j,f.E*f.C0^2):=by
  rw[DJ,coe_mapRingHom,←eq_rootMultiplicity_map (ι).injective]
  apply f.aRk
  rw[pow_one]
  let x:=BinaryIRSProfile.domain j
  by_cases b:(D.gj 1).eval x=0
  case neg=>exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr (ntm fc j b)) _
  have unit (U:Finset I) (a:∀i∈U,2≤D.k i):(loc U).eval x≠0:=by
    intro h
    have z:=fTr hx a
    rw[aum,DJ,eval_map_apply] at z
    exact z ((congrArg ι h).trans (map_zero ι))
  have ul:=unit (ueL s) (fun i hi=>(Finset.mem_filter.mp hi).2)
  have uo:=unit (off s) (fun i hi=>(Finset.mem_filter.mp hi).2.1)
  apply dvd_iff_isRoot.mpr
  change (f.E*f.C0^2).eval x=0
  have np:(loc (ueL s)^8*loc (off s)^8).eval x≠0:=by
    rw[eval_mul,eval_pow,eval_pow]
    exact mul_ne_zero (pow_ne_zero _ ul) (pow_ne_zero _ uo)
  refine (mul_eq_zero.mp ?_).resolve_left np
  rw[←eval_mul,←uhr.esK f fc]
  have nd:jF.eval x=0:=ujw j
  rcases hot with hz|hd
  ·change (D.gj 2).eval x=0 at hz
   simp only[op,eval_add,eval_mul,eval_pow,hz,nd,zero_mul,mul_zero,add_zero,zero_add,
      zero_pow (by decide:(2:ℕ)≠0)]
  have fv:=ujA.u7s (D:=D) j 0 (Or.inl rfl)
  rw[kj,coeff_zero_eq_eval_zero,taylor_eval,zero_add] at fv
  have fr:(D.f0.eval (C (D.y j))).eval x=0:=
    dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:2*1-0≠0)).trans fv)
  rw[eiP,u7q,Gy.ctP] at fr
  simp only[Gy.quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at fr
  obtain ⟨ba,ma⟩:=nrx (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
     x (D.y j) b hd (by simpa only[eval_add,eval_mul,eval_pow,eval_C] using fr)
  rw[uhr.dzk f] at ba
  rw[uhr.eyJ f] at ma
  rw[uhr.eyJ f,uhr.dzk f]
  have flat (P:K[X]):(P^2*(uhr.cap s f)^2).derivative=0:=by rw[←mul_pow,RA]
  rw[op,unR,derivative_mul (f:=jF),derivative_add,derivative_mul (f:=D.gj 1),
     derivative_mul (f:=D.gj 0),flat,flat]
  simp only[eval_add,eval_mul,eval_zero,nd,zero_mul,mul_zero,add_zero,zero_add,eval_mul] at ba ma ⊢
  simp only[ba,ma,mul_zero,zero_mul,add_zero]


include NL in
private theorem fCd
  (he:t.tier.e=13) {f:DF s} (m:aGI f T r U) (fc:f.C0.derivative=0) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (j:I) (kj:D.k j=1) (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (rx:(μ r).eval (DJ j)≠0) (hx:¬token D (some (DJ j))=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval (DJ j)=0∧μ (D.gj 2)∣A.coeff 13)
  (ur:U∣r^98000):
  t.uk6 (some (DJ j))+c≤(337/20:ℝ)+(113/25:ℝ)*ordK(DJ j,m.q):=by
  have tx:(μ T).eval (DJ j)≠0:=by
   rw[DJ,coe_mapRingHom,eval_map_apply]
   exact fun h=>cl ((_root_.map_eq_zero_iff ι ι.injective).mp h)
  let fare (k:ℕ):ℝ:=337/20+113/25*(ordK(DJ j,m.q):ℝ)-27/2*k
  have cheap : ∀k:ℕ,(C (X^k):BiPoly L)∣Push.RG W₀ H₀ h₀ (some (DJ j))→
    uiI t.tier.e≤fare k ∨ t.tier.e=13∧337/20≤fare k∧(0<k∨c=0∧
    ¬X^2∣(Push.RG W₀ H₀ h₀ (some (DJ j))).eval (C (ι (D.y j)))):=by
    intro k dv
    have fin:=m.finite t.ct tp aux (DJ j) hx dv
    simp only[u3y ur rx,rootMultiplicity_eq_zero tx,mul_zero,zero_add] at fin
    have fr:3*(k:ℝ)≤ordK(DJ j,m.q):=by exact_mod_cast fin
    have mn:337/20≤fare k:=by unfold fare;linarith only[fr,Nat.cast_nonneg (α:=ℝ) k]
    by_cases full:uiI t.tier.e≤fare k
    ·exact .inl full
    refine .inr ⟨he,mn,?_⟩
    by_cases EV:0<k
    ·exact .inl EV
    have small:¬1≤ordK(DJ j,f.E*f.C0^2):=by
      intro pe
      rw[m.eCl _ (m.support _ (by rw[aum];exact rx) (by rw[aum];exact tx))] at pe
      have per:(1:ℝ)≤ordK(DJ j,m.q):=by exact_mod_cast pe
      apply full
      rw[he]
      unfold fare
      rw[show k=0 by omega]
      rw[show uiI 13=(106:ℝ)/5 by norm_num[uiI],Nat.cast_zero,mul_zero,sub_zero]
      linarith only[per]
    refine .inr ⟨hc.resolve_right ?_,?_⟩
    ·rintro ⟨_,h,_⟩
     rw[DJ,coe_mapRingHom,eval_map_apply] at h
     exact small (m5Z fc j kj hx (.inl ((_root_.map_eq_zero_iff ι ι.injective).mp h)))
    intro two
    rw[dsF] at two
    exact small (m5Z fc j kj hx (.inr ((uxO j 2 _).mp two)))
  obtain ⟨k,dv,kO⟩:=t.gcc NL j kj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,he,h.2.2⟩) fare cheap
  norm_num [he,fare] at kO
  exact kO

include NL sd in
private theorem im2
  (he:t.tier.e=13) {f:DF s} (m:aGI f T r U) (fc:f.C0.derivative=0) (tp:uh7 D T) (rn:r≠0)
  (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)≤(if x∈aA2 D∧(μ T).eval x≠0 then (337/20:ℝ) else 0)+
    (17*(ordK(x,U):ℝ)+((-927/200:ℝ)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-
     (3027/200)*ordK(x,r)+(113/25:ℝ)*ordK(x,m.q)):=by
  have nonG:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  have posQ:=Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))
  have nonL:0≤(if x∈aA2 D∧(μ T).eval x≠0 then (337/20:ℝ) else 0):=by
   split_ifs <;> norm_num
  by_cases rx:(μ r).eval x=0
  ·have kO:=t.dsC NL sd rn rt aux x rx
   rw[t.chg he] at kO
   norm_num [he] at kO
   simp only[coe_mapRingHom] at nonG posQ nonL ⊢
   linarith only[kO,nonG,posQ,nonL]
  have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
  have uz:=u3y ur rx
  by_cases tx:(μ T).eval x=0
  ·have kO:=t.en9 NL sd m tp aux x hx tx uz
   rw[t.chg he] at kO
   simp only[he,show ¬(13:ℕ)=14 by decide,if_pos,if_neg,rz,uz,tx, ne_eq, not_true_eq_false, and_false,
    if_false,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero] at kO ⊢
   simpa only[coe_mapRingHom] using kO
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  by_cases lx:x∈aA2 D
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp lx
   have kj: D.k j=1:=(Finset.mem_filter.mp hj).2
   have jj:DJ j∈aA2 D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    rw[DJ,coe_mapRingHom,eval_map_apply] at tx
    exact fun h=>tx (by rw[h,map_zero])
   have kO:=t.fCd NL he m fc tp aux j kj cl rx hx 0 (.inl rfl) ur
   rw[if_pos ⟨jj,tx⟩]
   simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
   linarith only[kO,nonG]
  have zero:∀y,some x=some y→arA D T y=0:=by
   rintro y ⟨rfl⟩
   by_cases h:∃j,DJ j=x
   case neg=>exact u7v D T h
   obtain ⟨j,rfl⟩:=h
   rw[u0n,bdc,if_neg]
   rintro (hj|⟨hj,_⟩)
   ·apply hx
    rw[token,a8Y,a6p,if_pos hj]
   ·apply lx
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  obtain ⟨c,dv,kO⟩:=t.dzj NL he (some x) hx tz zero
  have fin:=m.finite t.ct tp aux x hx dv
  simp only[tz,uz,mul_zero,zero_add] at fin
  have finR:3*(c:ℝ)≤ordK(x,m.q):=by exact_mod_cast fin
  rw[if_neg (fun h=>lx h.1)]
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
  linarith only[kO,finR,nonG,Nat.cast_nonneg (α:=ℝ) c]

include NL sd in
private theorem iqS
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:DF s} (m:aGI f T r U) (fc:f.C0.derivative=0) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)+t.avI (some x)+(if x∈u8V D r T then (1:ℝ) else 0)≤(if x∈aA2 D ∧ (μ T).eval x≠0 then (337/20:ℝ) else 0)+
   ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+(113/25:ℝ)*ordK(x,m.q)) :=by
  have kO:=t.im2 NL sd he m fc tp rn ur rt aux x hx
  simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at kO ⊢
  split
  case isFalse=>
   rw[add_zero,avI]
   split
   case isFalse=>simpa using kO
   rename_i h
   have on:∃i,DJ i=x:=by
    by_contra off
    have e:=h.2
    simp [aCv,u7T D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.cxE sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:arA D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[aCv,u2K] at e
    rw[u0n,bdc]
    split_ifs at e ⊢<;>omega
   by_cases gp:0<ald W₀ t.tier.G a (some x)
   case neg=>simpa only[if_neg gp,add_zero] using kO
   have p:=t.ibx NL he ur m tp aux x hx rx tx zero gp h.2
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   have nn:0≤(if x∈aA2 D ∧ (μ T).eval x≠0 then (337/20:ℝ) else 0):=by split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_pos gp,show uc2 t.tier.e=23 by simp[uc2,he],if_pos (rfl:(23:ℝ)=23)]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.avI (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[avI,aCv,u7T D o]
    simp[avI,aCv,u2K,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.fCd NL he m fc tp aux j kj cl rx hx 1 (.inr ⟨rfl,vx,div⟩) ur
    have ll:DJ j∈aA2 D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
    rw[if_pos ⟨ll,tx⟩]
    simp only [rootMultiplicity_eq_zero (show ¬(μ r).IsRoot (DJ j) from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot (DJ j) from tx),u3y ur rx,
     Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(DJ j,(EuclideanDomain.gcd T (D.gj 0))))]

   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.RG W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.hVg NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.RG W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   have pay:=t.iqF NL he ur m tp aux x hx rx tx (u7v D T off)
   have nn:0≤(if x∈aA2 D ∧ (μ T).eval x≠0 then (337/20:ℝ) else 0):=by split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ald W₀ t.tier.G a (some x))]
include NL sd in
theorem lOX
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)+t.avI (some x)+(if x∈u8V D r T then (1:ℝ) else 0)≤(if x∈aA2 D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+ais t.tier.e*ordK(x,m.q)) :=by
  have kO:=t.hUW NL sd m tp rn ur rt aux x hx
  rw[t.chg he,aGl,if_neg (show t.tier.e≠14 by omega),add_zero] at kO
  simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at kO ⊢
  split
  case isFalse=>
   rw[add_zero,avI]
   split
   case isFalse=>simpa using kO
   rename_i h
   have on:∃i,DJ i=x:=by
    by_contra off
    have e:=h.2
    simp [aCv,u7T D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.cxE sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:arA D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[aCv,u2K] at e
    rw[u0n,bdc]
    split_ifs at e ⊢<;>omega
   by_cases gp:0<ald W₀ t.tier.G a (some x)
   case neg=>simpa only[if_neg gp,add_zero] using kO
   have p:=t.imB NL he ur m tp aux x hx rx tx zero gp h.2
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   have nn:0≤(if x∈aA2 D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_pos gp,show uc2 t.tier.e=23 by simp[uc2,he],if_pos (rfl:(23:ℝ)=23)]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.avI (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[avI,aCv,u7T D o]
    simp[avI,aCv,u2K,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.hJ9 NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
    rw[t.chg he] at p
    have ze:ordK(DJ j,r)=0:=rootMultiplicity_eq_zero rx
    have zt:ordK(DJ j,T)=0:=rootMultiplicity_eq_zero tx
    have zu:=u3y ur rx
    simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
    have ll:DJ j∈aA2 D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
    rw[if_pos ll] at p;rw[if_pos ⟨ll,tx⟩]
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(DJ j,(EuclideanDomain.gcd T (D.gj 0))))]
   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.RG W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.hVg NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    rw[he];unfold ais uiI;norm_num;split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.RG W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   have pay:=t.leG NL he ur m tp aux x hx rx tx (u7v D T off)
   have nn:0≤(if x∈aA2 D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ald W₀ t.tier.G a (some x))]
include NL sd in
theorem lOW
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:DF s} (m:aGI f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,(t.uk6 (some x)+t.avI (some x)))+(u8V D r T).card≤uiI t.tier.e*D.n1-(106/5)*(Df D T:ℝ)+
   (if t.tier.e=13 then 17 else 55/2)*U.natDegree+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+ais t.tier.e*(C₁:ℝ) ∧
   b03 D T r U+C₁+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.lOX NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.hWl r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈aA2 D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)≤uiI t.tier.e*D.n1-(106/5)*(Df D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=iaM D T S₁
    have ee:(((S₁.filter (fun x=>x∈aA2 D ∧ (μ T).eval x≠0)).card:ℝ)+(Df D T:ℝ))≤D.n1:=by exact_mod_cast e
    rw[he,show uiI 13=106/5 by norm_num[uiI]]
    linarith only[ee]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast aGI.cQL S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.UD sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.eb8 tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.aiz S₁ no) _).trans m.deg.le

include NL sd in
private theorem iqR
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:DF s} (m:aGI f T r U) (fc:f.C0.derivative=0) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,(t.uk6 (some x)+t.avI (some x)))+(u8V D r T).card≤(337/20:ℝ)*D.n1-(337/20:ℝ)*(Df D T:ℝ)+
   (if t.tier.e=13 then 17 else 55/2)*U.natDegree+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+(113/25:ℝ)*(C₁:ℝ) ∧
   b03 D T r U+C₁+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.iqS NL sd he div ur rt m fc tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.hWl r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈aA2 D ∧ (μ T).eval x≠0 then (337/20:ℝ) else 0)≤(337/20:ℝ)*D.n1-(337/20:ℝ)*(Df D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=iaM D T S₁
    have ee:(((S₁.filter (fun x=>x∈aA2 D ∧ (μ T).eval x≠0)).card:ℝ)+(Df D T:ℝ))≤D.n1:=by exact_mod_cast e
    linarith only[ee]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast aGI.cQL S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.UD sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.eb8 tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.aiz S₁ no) _).trans m.deg.le
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSum60

section UnitFlexSolve60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:aZq D T r U ℓ t.P t.Q)
theorem l20 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ)
  (kO:x+remote≤uiI k*n-(106/5)*(j:ℝ)+(if k=13 then 17 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-927/200) else 3)*t+(33/2)*g)-(if k=13 then 3027/200 else if k=14 then 121851/2000 else 40)*b+ais k*(q:ℝ) )
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+ais k*(l:ℝ)≤(if k=13 then 17 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*ais k*i+((if k=14 then (-15:ℝ) else if k=13 then (-927/200) else 3)*t+(33/2)*g)-(if k=13 then 3027/200 else if k=14 then 121851/2000 else 40)*b+
  ais k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(106/5)*(j:ℝ):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  unfold ais at kO ⊢
  split_ifs at kO sky ⊢<;> (try omega) <;>linarith only[kO,sky,r',rSky']

private theorem nts (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ) (hk:k=13)
  (kO:x+remote≤(337/20:ℝ)*n-(337/20:ℝ)*(j:ℝ)+(if k=13 then 17 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-927/200) else 3)*t+(33/2)*g)-(if k=13 then 3027/200 else if k=14 then 121851/2000 else 40)*b+(113/25:ℝ)*(q:ℝ) )
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 314/25 else if k=14 then 68/5 else 27)*(v:ℝ))
  (attic:v≤4*i+h ∨ i≤h) (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+(113/25:ℝ)*(l:ℝ)≤(if k=13 then 17 else 55/2)*(u:ℝ)+55*(i:ℝ)+((if k=14 then (-15:ℝ) else if k=13 then (-927/200) else 3)*t+(33/2)*g)-(if k=13 then 3027/200 else if k=14 then 121851/2000 else 40)*b+
  (113/25:ℝ)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+5*g)-5*j)+(337/20:ℝ)*n-(337/20:ℝ)*(j:ℝ):=by
  have r:314*(v:ℤ)+113*(q+l)≤1375*i+
    113*(7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+5*g)-5*j):=by omega
  have r':314*(v:ℝ)+113*(q+l)≤1375*i+
    113*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+5*g)-5*j):=by
    exact_mod_cast r
  subst k
  norm_num at kO sky ⊢
  linarith only[kO,sky,r']
include NL sd in
theorem meD
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(MA t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈MA t.W,t.avI x)+
   ais t.tier.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*ais t.tier.e*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   ais t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+uiI t.tier.e*D.n1-(106/5)*(Df D T:ℝ)+
   ((ac7 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=cvv f fc tp LS t.ct nodes rn un ur rt cp d
  obtain ⟨q,kO,fin⟩:=t.lOW NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,sky⟩:=t.dsI NL none (by rw[token];omega) (by simp)
  rw[t.chg he,show api (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=cNn f H M t.ct dv
  rw[t.hWh,t.fxH]
  have z:=l20 U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (Df D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (u8V D r T).card t.tier.e kO fin sky u
  have rem:((denominator (D.gj 2)).natDegree:ℝ)≤(u8V D r T).card+
    (((ac7 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast hWk un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  linarith only[z,rem]

include NL sd in
private theorem iqT
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(MA t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈MA t.W,t.avI x)+
   (113/25:ℝ)*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+55*(ix:ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   (113/25:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+(337/20:ℝ)*D.n1-(337/20:ℝ)*(Df D T:ℝ)+
   min 0 (((ac7 D).card:ℝ)+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=cvv f fc tp LS t.ct nodes rn un ur rt cp d
  obtain ⟨q,kO,fin⟩:=t.iqR NL sd he div ur rt m fc tp rn aux
  obtain ⟨v,dv,sky⟩:=t.dzj NL he none (by rw[token];omega) rfl (by simp)
  have u:=cNn f H M t.ct dv
  have attic:v≤4*ix+uhK D ix ∨ ix≤uhK D ix:=by
   have va:=ugi.cQW t.ct dv 2
   have vb:=ugi.cQW t.ct dv 1
   norm_num at va vb
   have lo:=D.hWF_lo
   clear * - va vb lo
   unfold uhK cost at *
   simp only [wY] at va vb lo
   omega
  rw[t.hWh,t.fxH]
  have z:=nts U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (Df D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (u8V D r T).card t.tier.e he kO fin (by simpa only[he,if_pos] using sky) attic u
  have rem:((denominator (D.gj 2)).natDegree:ℝ)≤(u8V D r T).card+
    (((ac7 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast hWk un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  have no:0≤((u8V D r T).card:ℝ):=Nat.cast_nonneg _
  rw[add_min]
  exact le_min (by linarith only[z,no]) (by linarith only[z,rem])
include NL sd in
theorem lKZ
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈MA t.W,t.uk6 x)+(∑x∈MA t.W,t.avI x)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*ais t.tier.e*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   ais t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+
   aq5 t.tier.e*(ac7 D).card+(if t.tier.e=14 then 182/5 else 37)*D.n3+uiI t.tier.e*D.n1-(106/5)*(Df D T:ℝ)+
   ((ac7 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  have a:=t.meD NL sd he div f fc tp LS nodes rn un ur rt cp d H M aux
  have b:=t.l2D NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=MA t.W)
    (fun x=>token D x=1) (t.uk6)
  linarith only[a,b,c]

include NL sd in
private theorem iCq
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈MA t.W,t.uk6 x)+(∑x∈MA t.W,t.avI x)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+55*(ix:ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   (113/25:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+
   (2403/100)*D.n3+(337/20:ℝ)*D.n1-(337/20:ℝ)*(Df D T:ℝ)-(51/2000)*(ac7 D).card+
   min 0 (((ac7 D).card:ℝ)+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  have a:=t.iqT NL sd he div f fc tp LS nodes rn un ur rt cp d H M aux
  have b:(∑x∈(MA t.W).filter (fun x=>token D x=1),t.uk6 x)+(51/2000)*(ac7 D).card≤
   (113/25:ℝ)*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)-11*D.n3)+(2403/100)*D.n3:=by
   rw[t.hV6]
   have hb:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.iqG NL clear f i (Finset.mem_filter.mp hi).2 he
   have sub:(ugY D).filter (fun i=>i∈ac7 D)=ac7 D:=by
    ext i
    simp only[Finset.mem_filter]
    exact ⟨And.right,fun m=>⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.1⟩,m⟩⟩
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,dyH,←Nat.cast_sum] at hb
   rw[←Finset.sum_filter,sub,Finset.sum_const,nsmul_eq_mul,mul_one] at hb
   linarith only[hb]
  simp only [he,if_pos,if_neg (by decide:¬(13:ℕ)=14),aq5,Nat.cast_ofNat,sub_self,max_self,zero_mul,zero_add] at a ⊢
  have c:=Finset.sum_filter_add_sum_filter_not (s:=MA t.W)
    (fun x=>token D x=1) (t.uk6)
  linarith only[a,b,c]
include NL sd in
theorem uAgy (gift:ℝ) (valid:t.bAh ℓ gift)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤11650) (hht:H₀≤4596300) (hs:ℓ+Df D T≤1476421):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=UT t.tier.e
  let η:ℝ:=ue3 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:ℝ:=(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*ais t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-927/200) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 3027/200 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
   ais t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
      (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
       5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Df D T)+
   aq5 t.tier.e*(ac7 D).card+(if t.tier.e=14 then 28 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(Df D T:ℝ) else if t.tier.e=13 then (106/5)*(Df D T:ℝ) else 0)+
   (if t.tier.e=13 then (((ac7 D).card:ℝ)+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree) else 0)
  6*z*(ht+4*width'+η*(1476421-(ℓ:ℝ)-Df D T))-3*z^2*(w+2*width')≤
   budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0)-(if t.tier.e=13∨t.tier.e=14 then uc2 t.tier.e/8*gift else 0)+
   (if t.tier.e=14∧gift≠0 then (71:ℝ)/125*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+Df D T≤1476421:=by exact_mod_cast hs
  intro w ht z η wh budget
  by_cases he:t.tier.e=13
  ·rw[if_pos (Or.inl he: t.tier.e=13∨t.tier.e=14),if_neg (show t.tier.e≠14 by omega),add_zero]
   apply t.dHb sd (Or.inl he) gift budget valid (by unfold aRi;linarith only[hn]) (by unfold aRi;linarith) width hht
   unfold budget
   simpa only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero,sub_zero] using t.lKZ NL sd he (top he) f fc tp LS nodes rn un ur rt cp d H M aux tp.clear
  have pay:(∑x∈MA t.W,t.avo x)+(∑x∈MA t.W,t.aGl x)≤budget:=by
   unfold budget
   simpa only [if_neg he,add_zero] using t.lK0 NL sd f fc tp LS nodes rn un ur rt cp d H M aux tp.clear
  by_cases q:t.tier.e=14
  ·rw[if_pos (Or.inr q:t.tier.e=13∨t.tier.e=14)]
   apply t.dHb sd (Or.inr q) gift _ valid (by unfold aRi;linarith only[hn]) (by unfold aRi;linarith) width hht
   simp only [aGl,if_pos q] at pay
   have p:=t.fxN (budget-∑x∈MA t.W,t.avI x) (le_sub_iff_add_le.mpr pay)
   linarith only[p]
  rw[if_neg (show ¬(t.tier.e=13∨t.tier.e=14) by omega),sub_zero,
    if_neg (show ¬(t.tier.e=14∧gift≠0) from fun z=>q z.1),add_zero]
  apply t.gah (aRi D T ℓ) (budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0)) (by unfold aRi;linarith only[hn])
    (by unfold aRi;linarith) (t.fvf sd) width hht
  apply t.fxN budget
  simpa [aGl,q] using pay
include NL sd in
private theorem iCl (eq:t.tier.e=14) (gift:ℝ) (valid:t.bAh ℓ gift)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤11650) (hht:H₀≤4596300) (hs:ℓ+Df D T≤1476421):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=UT t.tier.e
  let η:ℝ:=ue3 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:=dwT (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
   ix (uhK D ix) (Df D T) (denominator (D.gj 2)).natDegree
   (EuclideanDomain.gcd T (D.gj 0)).natDegree
  6*z*(ht+4*width'+η*(1476421-(ℓ:ℝ)-Df D T))-3*z^2*(w+2*width')≤
   budget+((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317)-uc2 t.tier.e/8*gift+
   (if t.tier.e=14∧gift≠0 then (71:ℝ)/125*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+Df D T≤1476421:=by exact_mod_cast hs
  intro w ht z η wh budget
  have pay:(∑x∈MA t.W,t.avo x)+(∑x∈MA t.W,t.avI x)≤budget:=by
   unfold budget dwT
   simpa only[aGl,if_pos eq] using t.iCr NL sd eq f fc tp LS nodes rn un ur rt cp d H M aux tp.clear
  apply t.dHb sd (Or.inr eq) gift _ valid (by unfold aRi;linarith only[hn]) (by unfold aRi;linarith) width hht
  have p:=t.fxN (budget-∑x∈MA t.W,t.avI x) (le_sub_iff_add_le.mpr pay)
  rw[if_pos eq] at p
  linarith only[p]


include NL sd in
private theorem iCk (eq:t.tier.e=13) (top:μ (D.gj 2)∣A.coeff 13) (gift:ℝ) (valid:t.bAh ℓ gift)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤11650) (hht:H₀≤4596300) (hs:ℓ+Df D T≤1476421):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=UT 13
  let η:ℝ:=ue3 13
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:=dwS (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
   ix (uhK D ix) (Df D T) (denominator (D.gj 2)).natDegree
   (ac7 D).card (EuclideanDomain.gcd T (D.gj 0)).natDegree
  6*z*(ht+4*width'+η*(1476421-(ℓ:ℝ)-Df D T))-3*z^2*(w+2*width')≤
   budget-uc2 13/8*gift-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc 13*t.tier.G+
   (13*ht+4*t.tier.J-4*13*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+Df D T≤1476421:=by exact_mod_cast hs
  intro w ht z η wh budget
  have v:=t.iCq NL sd eq top f fc tp LS nodes rn un ur rt cp d H M aux tp.clear
  have pay:(∑x∈MA t.W,t.uk6 x)+(∑x∈MA t.W,t.avI x)≤budget:=by
   unfold budget dwS
   simp only[eq,if_pos,show ¬(13:ℕ)=14 by decide,if_neg,if_false,Nat.cast_ofNat,
    show aq5 13=0 by norm_num[aq5],show uiI 13=106/5 by norm_num[uiI],zero_mul,zero_add,add_zero] at v
   linarith only[v]
  have OZ:=t.dHb sd (Or.inl eq) gift budget valid (by unfold aRi;linarith only[hn])
    (by unfold aRi;linarith) width hht pay
  simpa only[eq,show (13:ℕ)≠14 by decide,Nat.cast_ofNat,false_and,if_false,add_zero,aRi] using OZ

end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Gy.Push
theorem lPT (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ)
  (blo:b≤11650) (zm:z≤5410) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:160000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5300) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (mI:e=13→False)

  (kU:e=14→712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 12780*n) <
    797967*n+966375*v+318375*u+388125*hG+5887350*limit+223678764711+7965*gift)
  (kJ:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2828953809489)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=UT e
  let η:ℝ:=ue3 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*DF.ais e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-927/200) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 3027/200 else if e=14 then 7071/100 else 40)*b+
   DF.ais e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   aq5 e*tags+(if e=14 then 28 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (106/5)*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1476421-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13∨e=14 then uc2 e/8*(gift/20) else 0)+
   (if e=14∧gift≠0 then (71:ℝ)/125*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   uhc e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  interval_cases e
  ·exact mI rfl


  ·specialize kU rfl
   have k:=ge (by decide)
   norm_num[uc2,UT,ue3,DF.ais,aq5,uiI,uhc,max_def] at pay k
   by_cases zg:gift=0 <;> simp [zg] at pay kU <;>
    linarith only[al,kU,gl,jhi,pay]
  ·have k:=ge (by decide)
   norm_num[uc2,UT,ue3,DF.ais,aq5,uiI,uhc,max_def] at pay k
   linarith only[al,kJ,k,jhi,pay]
theorem lPU (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (ne:e=15)
  (blo:b≤11650) (zm:z≤5410) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:160000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5300) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (kJ:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2828953809489)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=UT e
  let η:ℝ:=ue3 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*DF.ais e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-927/200) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 3027/200 else if e=14 then 7071/100 else 40)*b+
   DF.ais e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   aq5 e*tags+(if e=14 then 28 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (106/5)*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1476421-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13∨e=14 then uc2 e/8*(gift/20) else 0)+
   (if e=14∧gift≠0 then (71:ℝ)/125*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   uhc e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  subst e
  have k:=ge (by decide)
  norm_num[uc2,UT,ue3,DF.ais,aq5,uiI,uhc,max_def] at pay k
  linarith only[al,kJ,k,jhi,pay]
private theorem nuD (t n m v b u z i a J τ ℓ hG limit G j gift:ℝ)
  (gl:0≤G) (ge:14*(1048575+i)≤j)
  (jhi:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (kU:967590*t+919566*m+5862150*b+1604700*z+2222820*i+3575160*J+7737660*ℓ+(if gift=0 then 0 else 25560*n)<
    2117934*n+1215000*v+180000*u+517500*hG+11774700*limit+450000*a+310517447922+15930*gift)
  (pay:let w:ℝ:=1048575+i
   let ht:ℝ:=4*w+t
   let q:ℝ:=UT 14
   let η:ℝ:=ue3 14
   let width':ℝ:=b-limit+z
   6*q*(ht+4*width'+η*(1476421-ℓ-J))-3*q^2*(w+2*width')≤
    dwT t n m v b u z i a J τ hG+(j-14*w)/(500/2317)-uc2 14/8*(gift/20)+
    (if gift=0 then 0 else (71:ℝ)/125*n)-(29-3*(η+3)^2)*(2097152-n-m)-
    uhc 14*G+(14*ht+4*j-4*14*w)+70+G/100000):False:=by
  by_cases h:gift=0 <;>
   norm_num[h,dwT,UT,ue3,uhc,uc2] at pay kU <;>
   linarith only[gl,jhi,pay,kU]

private theorem nuC (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ)
  (pn:0≤n) (pm:0≤m) (gl:0≤G) (gp:0≤gift)
  (jhi:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (mI:((190800*t+75508*n+234008*m+155106*b+138852*J+9745*tags+533352*ℓ < 256900*v+136400*u+10000*τ+61000*hG+848856*limit+70372*i+1094*z+58679356308+1437*gift) ∨ (190800*t+65508*n+234008*m+155106*b+138852*J+533352*ℓ < 256900*v+146400*u+255*tags+61000*hG+848856*limit+70372*i+11094*z+58679356308+1437*gift)))
  (pay:let w:ℝ:=1048575+i
   let ht:ℝ:=4*w+t
   let q:ℝ:=UT 13
   let η:ℝ:=ue3 13
   let width':ℝ:=b-limit+z
   6*q*(ht+4*width'+η*(1476421-ℓ-J))-3*q^2*(w+2*width')≤
    dwS t n m v b u z i a J τ tags hG-uc2 13/8*(gift/20)-
    (29-3*(η+3)^2)*(2097152-n-m)-uhc 13*G+(13*ht+4*j-4*13*w)+70+G/100000):False:=by
  norm_num[dwS,UT,ue3,uhc,uc2] at pay
  rcases mI with p|p
  ·linarith only[gp,gl,jhi,pay,p,min_le_right (0:ℝ) (tags+n+u+z-τ)]
  linarith only[gp,gl,jhi,pay,p,min_le_left (0:ℝ) (tags+n+u+z-τ)]

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
def dhb (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2828953809489)
def ezD (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  ((190800*t+75508*n+234008*m+155106*b+138852*J+9745*tags+533352*ℓ < 256900*v+136400*u+10000*τ+61000*hG+848856*limit+70372*i+1094*z+58679356308+1437*gift) ∨ (190800*t+65508*n+234008*m+155106*b+138852*J+533352*ℓ < 256900*v+146400*u+255*tags+61000*hG+848856*limit+70372*i+11094*z+58679356308+1437*gift)) ∧

  (967590*t+919566*m+5862150*b+1723950*z+2222820*i+3822660*J+7737660*ℓ+(if gift=0 then 0 else 25560*n)<
   2117934*n+1215000*v+180000*u+450000*hG+11774700*limit+310517447922+15930*gift) ∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2828953809489)
def bOa (t n m v b u z i a J τ ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  967590*t+919566*m+5862150*b+1604700*z+2222820*i+3575160*J+7737660*ℓ+(if gift=0 then 0 else 25560*n)<
   2117934*n+1215000*v+180000*u+517500*hG+11774700*limit+450000*a+310517447922+15930*gift

def bEV (t n m v b u z i a J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  ((190800*t+75508*n+234008*m+155106*b+138852*J+9745*tags+533352*ℓ < 256900*v+136400*u+10000*τ+61000*hG+848856*limit+70372*i+1094*z+58679356308+1437*gift) ∨ (190800*t+65508*n+234008*m+155106*b+138852*J+533352*ℓ < 256900*v+146400*u+255*tags+61000*hG+848856*limit+70372*i+11094*z+58679356308+1437*gift))

def i1R (e t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (e=13→False) ∧

  (e=14→(712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 12780*n) <
    797967*n+966375*v+318375*u+388125*hG+5887350*limit+223678764711+7965*gift)) ∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2828953809489)
def bY6 (t n m v b u z i a J τ tags ℓ hG limit k:ℕ):Prop:=
  bEV t n m v b u z i a J τ tags ℓ hG limit ∧

  ((712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ <
    797967*n+878625*v+318375*u+388125*hG+5887350*k+223678764711) ∨ bOa t n m v b u z i a J τ ℓ hG k) ∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2828953809489)

end
section
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {ix limit ℓ:ℕ} {a A:BiPoly L}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open DF (ais)
set_option maxHeartbeats 2000000
variable (t:ah3 D T ix (r.natDegree-limit) dL a A)
include NL in
theorem mGh {gift:ℕ} (eq:t.tier.e=15) (paid:t.bAh ℓ ((gift:ℝ)/20)) (sd:aZq D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Df D T≤1476421)
  (db:limit≤r.natDegree)
  (gate:dhb (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Df D T)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤11650:=by have:=fund.mix;omega
  have h:H₀≤4596300:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.uAgy NL sd _ paid top f fc tp LS nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
  have kJ:=gate
  apply lPU (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (Df D T) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e eq
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤11650 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤5410 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:5300≤5300)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  exact_mod_cast kJ
include NL in
theorem fPd {gift:ℕ} (paid:t.bAh ℓ ((gift:ℝ)/20)) (sd:aZq D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Df D T≤1476421)
  (db:limit≤r.natDegree)
  (gate:i1R t.tier.e (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Df D T)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤11650:=by have:=fund.mix;omega
  have h:H₀≤4596300:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.uAgy NL sd _ paid top f fc tp LS nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
  obtain ⟨mI,kU,kJ⟩:=gate
  apply lPT (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (Df D T) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤11650 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤5410 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:5300≤5300)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·exact mI
  ·intro hh;specialize kU hh
   by_cases zg:gift=0 <;> simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at kU ⊢ <;> exact_mod_cast kU
  exact_mod_cast kJ
include NL in
theorem fPf {gift:ℕ} (e:t.tier.e=14) (paid:t.bAh ℓ ((gift:ℝ)/20)) (sd:aZq D T r U ℓ t.P t.Q)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Df D T≤1476421)
  (db:limit≤r.natDegree)
  (gate:bOa (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (Df D T)
    (denominator (D.gj 2)).natDegree ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤11650:=by have:=fund.mix;omega
  have h:H₀≤4596300:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.iCl NL sd e _ paid f fc tp LS nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  simp only[e,true_and,ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
  apply nuD (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (Df D T) (denominator (D.gj 2)).natDegree ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift
    (Nat.cast_nonneg _) _ _ _ _
  ·have lo:=t.tier.lower (by omega)
   rw[e] at lo
   exact_mod_cast lo
  ·exact_mod_cast t.tier.le
  ·unfold bOa at gate
   by_cases zg:gift=0 <;>simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at gate ⊢ <;>exact_mod_cast gate
  have cond:((if (gift:ℝ)≠0 then (71:ℝ)/125*D.n0 else 0))=
      (if (gift:ℝ)=0 then 0 else (71:ℝ)/125*D.n0) :=by
   by_cases h:(gift:ℝ)=0
   ·rw[if_neg (not_not_intro h),if_pos h]
   ·rw[if_pos h,if_neg h]
  rw[cond] at pay
  exact pay

include NL in
theorem fPe {gift:ℕ} (e:t.tier.e=13) (top:μ (D.gj 2)∣A.coeff 13) (paid:t.bAh ℓ ((gift:ℝ)/20)) (sd:aZq D T r U ℓ t.P t.Q)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Df D T≤1476421)
  (db:limit≤r.natDegree)
  (gate:bEV (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (Df D T)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤11650:=by have:=fund.mix;omega
  have h:H₀≤4596300:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.iCk NL sd e top _ paid f fc tp LS nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  apply nuC (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (Df D T) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _ pay
  ·exact_mod_cast t.tier.le
  unfold bEV at gate
  exact_mod_cast gate

include NL in
theorem k3Y {gift:ℕ} (paid:t.bAh ℓ ((gift:ℝ)/20)) (sd:aZq D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Df D T≤1476421)
  (db:limit≤r.natDegree)
  (gate:ezD (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Df D T)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  apply t.fPd NL paid sd top f fc tp LS nodes rn un ur rt cp d H M aux fund j db
  refine ⟨?_,?_,gate.2.2⟩
  swap
  ·intro he
   exfalso
   apply t.fPf NL he paid sd f fc tp LS nodes rn un ur rt cp d H M aux fund j db
   have g:=gate.2.1
   unfold bOa
   clear * - g
   omega
  intro he
  exfalso
  apply t.fPe NL he (top he) paid sd f fc tp LS nodes rn un ur rt cp d H M aux fund j db
  exact gate.1



private theorem nry (u v n:ℕ) (h:u<v):
  u+(if (0:ℕ)=0 then 0 else 12780*n)<v+6000*0:=by
 simpa only [if_true, Nat.mul_zero, Nat.add_zero] using h

include NL in
theorem fUx (sd:aZq D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D T) (LS:aDZ D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Df D T≤1476421)
  (k:ℕ) (lk:limit≤k) (kr:k≤r.natDegree)
  (short:t.tier.e=14→∀i,(t.Q i).natDegree≤r.natDegree-k+T.natDegree)
  (gate:bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (Df D T)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit k):False:=by
  obtain ⟨g13,g14,g15⟩:=gate
  let r₀:=if t.tier.e=14 then k else limit
  have paid:t.bAh ℓ (((0:ℕ):ℝ)/20):=.inl (by norm_num)
  have rk:r₀≤r.natDegree:=by unfold r₀;split<;>omega
  have qd(i:↥t.KT):(t.Q i).natDegree≤r.natDegree-r₀+T.natDegree:=by
   unfold r₀
   split_ifs with he
   ·exact short he i
   exact t.qd i
  let t':ah3 D T ix (r.natDegree-r₀) dL a A:={t with qd:=qd}
  have x13:t.tier.e=13→False:=by
   intro he
   exact t.fPe (gift:=0) NL he (top he) paid sd f fc tp LS nodes rn un ur rt cp d H M aux fund j (lk.trans kr) g13





  have x14:t.tier.e=14→(712170*(cost D)+720783*D.n1+2554875*r.natDegree+901350*T.natDegree+524160*ix+1748205*(Df D T)+3868830*ℓ <
    797967*D.n0+966375*D.n3+318375*U.natDegree+388125*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5887350*k+223678764711):=by
   intro he
   rcases g14 with v|v
   ·clear * - v;omega
   have eq:r₀=k:=by simp[r₀,he]
   rw[←eq] at v
   exact (t'.fPf (gift:=0) NL he paid sd f fc tp LS nodes rn un ur rt cp d H M aux fund j rk v).elim
  apply t'.fPd (gift:=0) NL paid sd top f fc tp LS nodes rn un ur rt cp d H M aux fund j rk
  refine ⟨?_,?_,?_⟩
  ·exact x13


  ·change t.tier.e=14→_
   intro he
   have eq:r₀=k:=if_pos he
   rw[eq]
   exact nry _ _ _ (x14 he)
  have hl:limit≤r₀:=by unfold r₀;split<;>omega
  clear * - hl g15
  omega
end ah3
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSolve60

section UnitPlainBase60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
theorem mkX {a b c p q w:ℕ} (lo:5242875≤w+1)
 (ea:a≤c) (eb:b≤c+2*1048575) (ec:c=w+1-5242875)
 (ep:p≤w-2*1048575) (eq:q≤w-4*1048575):
 (a+4*0+5242874≤w)∧(b+2*0+2+5242874≤2097152+w)∧
 (p+2*1048575+0≤w)∧(q+4*1048575+3*0≤w)∧
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575≤2*w+1)∧
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0≤2*w+1:=by omega
theorem eir (D:kA):uj3 D 0∧uro D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree≤D.W_F-2*1048575:=by
  rw[h]
  exact D.ulA 1
 have q:(Mi D 2).natDegree≤D.W_F-4*1048575:=by
  rw[h]
  exact D.ulA 2
 obtain ⟨a,b,c,d,e,f⟩:=mkX (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.hWF_lo (afM D).1 (afM D).2.1 rfl p q
 have sl:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem fwG (D:kA):uh7 D 1∧aDZ D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem u9D (D:kA):Df D 1=0:=by
 have:=ulf D (t:=1) one_ne_zero
 simpa using this
variable {P:K→ K[X]} {U:Finset K}
include N in
theorem fvj {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative∧D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)∧E(φ p) D.f1≠0:=by
 have e (A:BiPoly K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.map1,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem liL (D:kA) (p:K[X]) (pd:p.natDegree≤1048575):
 (acq D p 1).natDegree≤4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=afM D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[acq,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainBase60

section UnitPlainRecover60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {I₀ I₁ J₀ J₁:Type}
include N NL in
theorem gaI (D:kA) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (F:aSY L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (S₀ T:ℕ) (st:4*T≤ S₀)
  (bWO:dhf (cost D) (1:K[X]).natDegree
   (1:K[X]).natDegree 0 δ S₀ T (F.cost+R.cost) 0)
  (ok:
     ∀y∈U,dhX F R D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=bWO
  let m:K[X]:=1
  have md:m.natDegree≤(1:K[X]).natDegree:=le_rfl
  have tt (y:K) (hy:y∈U):Nonempty (aQ6 d D.f1 D.f0 1 m 1 (tag y)
    ((1:K[X]).natDegree+(1:K[X]).natDegree)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+(4*1048575+cost D+4*(1:K[X]).natDegree))
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+3*(4*1048575+cost D+4*(1:K[X]).natDegree)-2)):=by
   have eq:φ (A y)=φ 1*tag y:=by rw[map_one,one_mul,ae y hy]
   simp only[natDegree_one,add_zero,mul_zero]
   exact bH2 N (u2T D) (A y) 1 1 m (acq D (A y) 1) _ (dy y hy).1 eq
    (by simpa only [map_one,one_pow,one_mul] using (b4n D _ _ _ eq).1) one_ne_zero (one_dvd _) 0 1048575
    (4*1048575+cost D) natDegree_one.le (ad _ hy) (by simpa using ad y hy)
    (by simp[m]) (liL D _ (ad _ hy))
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+0) (4*1048575+cost D)
     (1:K[X]).natDegree (1:K[X]).natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a (1:K[X])≠0:=Polynomial.map_ne_zero (one_ne_zero: (1:K[X])≠0)
  obtain ⟨W,wd,valid⟩:=(hRc NL span view F R (1:K[X]) m).add (agW.gyX Q tn mm ce mc (pc.trans (by decide)))
  have td:(a (1:K[X])).natDegree=(1:K[X]).natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.bPR W
  have le:finrank L W≤ finrank K V:=Q.hO4 W
  rw[agW.dim] at wd
  have rank:11*k< finrank K V:=by omega
  refine lZV N D tag Q m V U dy many kp ?_ rank ce mc pc
  intro _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:aQ6 d D.f1 D.f0 (1:K[X]) m (1:K[X]) (tag y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:u7E D.f1 D.f0 (tag y) dL:=by
   unfold u7E
   rw[←urU,←urU,←(cK7 N NL _).1,←map_mul]
   exact congrArg (awl K L) ((dy y hy).1)
  have plan:=ok y hy
  rw[←dd] at plan
  exact jR3 N NL span view F R kp (one_ne_zero: (1:K[X])≠0) rfl trav (md.trans bw) (one_ne_zero: (1:K[X])≠0) (one_ne_zero: (1:K[X])≠0) rfl dy st
   (jS:=0) (by rw[dd];simp) p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
include N NL in
theorem mes (D:kA) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (de:δ≤4*0+2) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (P₀:aSY L I₀ J₀) (P₁:aSY L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (E₀ S₀ T Debt:ℕ)
  (ac8:uol (cost D) (1:K[X]).natDegree (1:K[X]).natDegree 0)
  (e:E₀+3*1476421=4*1048575+cost D+74963)
  (s:64362820+8*E₀≤ S₀+Debt) (sd:Debt≤145100)
  (tr:7232179+2*E₀+Debt≤ T+257600) (tmax:T≤12000000)
  (tight:13631475+4*(1:K[X]).natDegree+17*(1:K[X]).natDegree+0+3*cost D+3*δ≤2*T)
  (tax:uol.cL8 (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
   0 δ S₀ T E₀ 0 (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
  (pay₀:
     ∀y∈U,dhX P₀ R₀ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T)
  (pay₁:
     ∀y∈U,dhX P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (S₀+T-(7232179+2*E₀)) T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases ac8.gav de e s sd tr tight tax with a|b
  ·exact gaI N NL D tag U dy many A ad ae δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact gaI N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:pX D}
local notation "τ" => (fun y:K=>φ (P y))
theorem hTw (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem hOc (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981≤(uff D (P y) 1 1).card+(ℓ+2560)):
 ME D U P (fun _=>1) 1 1 1 1 0 (bdW D ℓ 1):=by
 rw[bdW,u9D,add_zero,add_comm 2560]
 exact ME.scalar inj deg graph fits
private theorem nuk {Z₀ width δ:ℕ} (ok:bdu s 1 1 1 0 0 ℓ)
 (tr:7307142+aLE D+255≤Z₀+a5T D ℓ 1 1 1 1)
 (hw:width≤3700) (band:width≤256∨7307142+aLE D+57600≤Z₀+a5T D ℓ 1 1 1 1)
 (de:δ≤2) (e₀:aLE D+3*1476421=4*1048575+cost D+74963):
 7232179+2*aLE D+(bno D ℓ 1 1 1+width)≤Z₀+257600 ∧
 13631475+4*(1:K[X]).natDegree+17*(1:K[X]).natDegree+0+3*cost D+3*δ≤2*Z₀:=by
 have tm:=And.intro ok.capMass ok.time
 clear * - tm tr e₀ hw band de
 unfold bno
 unfold a5T at tr band
 rw[natDegree_one] at tr tm band ⊢
 omega
private theorem nuf (extra:5124447629+41100*D.n3+5100*(off s).card+212144*ℓ+1500*(ME.aO7 D).card < 21453*cost D+21906*D.n1+25106*D.n0):
 5124447629+41100*D.n3+5100*(off s).card+202775*0+277338*(1:K[X]).natDegree+52022*(1:K[X]).natDegree+
     354475*(1:K[X]).natDegree+61622*(EuclideanDomain.gcd 1 (D.gj 0)).natDegree+212144*ℓ+212144*Df D 1+1500*(ME.aO7 D).card <
     21453*cost D+21906*D.n1+383976*0+25106*D.n0+305600*0:=by
 have hz:(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
  simpa using natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa only[natDegree_one,u9D,hz,mul_zero,add_zero] using extra
set_option maxRecDepth 17000 in
include N NL in
theorem djC
 (ct:adH D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981≤(uff D (P y) 1 1).card+(ℓ+2560))
 (many:59000000000≤U.card)
 (ok:bdu s 1 1 1 0 0 ℓ) (extra:5124447629+41100*D.n3+5100*(off s).card+212144*ℓ+1500*(ME.aO7 D).card < 21453*cost D+21906*D.n1+25106*D.n0):
 ∃ V:Finset RatK,V⊆U.image τ∧73000000≤ V.card ∧
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
 have dy (y:K) (hy:y∈U):=fvj N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=hOc inj deg graph fits
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=hJ8 NL N a ct s cap (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=gzo NL N a (.inl rfl) ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=mfV a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
    ((hTw inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨e₀,e₁,dl,_⟩:=u6j a ok hw
 have payDrag79:=fzz a ok (Z₀:=Z₀) (width:=width) (by clear * - tr;omega) (.inr (nuf extra)) hw de c₀ c₁

 obtain ⟨time,tight80⟩:=nuk ok tr hw band de e₀
 have d₀:=fun (y:K) (hy:y∈W)=>lst a ok f top de (sw hy) (by simp) hw (pay y hy)
 obtain ⟨V,sv,nv,result⟩:=mes N NL D τ W (fun y hy=>dy y (sw hy))
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
   δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
   (aLE D) (uxd D ℓ 1 1 1 0 width) Z₀ (bno D ℓ 1 1 1+width)
   ok.ac8 e₀ ((Nat.le_add_right _ (6*0)).trans_eq e₁.symm) dl time zmax tight80 payDrag79
   (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using d₀ y hy false)
   (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using d₀ y hy true)
 have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainRecover60

section UnitPlainPrice60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:pX D}
local notation "τ" => (fun y:K=>φ (P y))
theorem dsH (D:kA):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {ℓ:ℕ} {s:pX D}
theorem eiN (D:kA):∀i:I,D.k i=1→(1:K[X]).eval (BinaryIRSProfile.domain i)=0→
    Nonempty (aDS D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
theorem utq (ct:adH D) (input:ui1 s) (le:ℓ≤D.n0)
 (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300) {Di:ℕ} (small:Di≤u0P D)
 (δ:ℤ) (pos:0≤δ) (gl:2*(Di:ℤ)≤(D.n0:ℤ)+δ)
 (subloss:4*(ℓ:ℤ)+δ≤D.n0+300) (subcap:2*(ℓ:ℤ)+δ≤D.n0)
 (bad66:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+(if 117800≤((D.n0:ℤ)+D.n1+D.n3) then 110000000000 else 0)+1600000000*δ≤351792028000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 bdu s 1 1 1 0 0 ℓ∧(5124447629+41100*D.n3+5100*(off s).card+212144*ℓ+1500*(ME.aO7 D).card < 21453*cost D+21906*D.n1+25106*D.n0)∧(uu9 (cost D+Di) (320963) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 Di 0 0) ∧
 ezD (cost D) D.n0 D.n1 D.n3 0 0 0 0 0
  (denominator (D.gj 2)).natDegree (ac7 D).card Di 0 0 (160*Di-(160*ℓ+8*D.n0)):=by
 have uju:1000000*(cost D:ℤ)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-
   74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(((ac7 D).card:ℤ)-D.n3)<297478000000:=by
  have tags:(ac7 D).card≤Ef.HV D+D.n3:=by
   unfold Ef.HV n3
   rw[←urY]
   have sub:ac7 D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3≤D.k i):=by
    intro i hi
    obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases h:3≤D.k i
    ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
   exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3≤D.k i)))
  have h:=D.hWF_lo
  have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at h ⊢;omega
  rw[nc]
  obtain ⟨_,_,neg,_⟩:=input
  by_contra! paid
  apply neg
  unfold ujH
  iterate 9 right
  left
  right
  left
  clear * - paid tags
  omega
 have low80:=input.che.2
 have a4H:=input.a4H
 have high:=input.eB1
 obtain ⟨f,fc,neg81,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=eir D
 obtain ⟨tp,LS⟩:=fwG D
 have width:=hBr (r:=1) (U:=1) f fc tp LS ct (eiN D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have db79:=ugi.fNT (r:=1) (U:=1) ct f fc tp LS (eiN D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have aIp:10*(D.n3:ℤ)+(off s).card≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have cap:11*(D.n3:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((denominator (D.gj 2)).natDegree:ℤ)≤cost D:=by
  have e:=HE.Iu.u7o (D:=D) (T₀:=1) (by simp)
  have:= (afM D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[←nc] at tail
 have jR:4300000000000+1600000000*δ≤351792028000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad66
  split_ifs at bad66 <;> omega
 have base:4300000000000+(if 117800≤((D.n0:ℤ)+D.n1+D.n3) then 110000000000 else 0)≤351792028000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad66 pos
  split_ifs at * <;> omega
 have ex81:1000000*(cost D:ℤ)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
    1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<298224000000:=by
  have h:=D.hWF_lo
  have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at h ⊢;omega
  rw[nc]
  by_contra! paid
  apply neg81
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV D)
  clear * - paid ex
  omega
 have cash:=m07 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (off s).card ex81 (by clear * - a4H; omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) cap aIp (by exact_mod_cast half) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (by clear * - tail; omega) dg low80 base
 have blend:=mlU (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ac7 D).card Di (off s).card
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (fqQ D))) cap aIp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - tail; omega) dg (by clear * - a4H; omega) δ pos gl jR
 have splitLoss:Di=0∨4*Di+cost D≤320963+2*D.n3:=by
  have h:=lSs D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear * - h small
  omega
 have gate:=mlV (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ac7 D).card Di δ
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (fqQ D))) cap (by clear * - tail; omega) dg (by clear * - tail;omega) uju (by clear * - tail; omega) (by clear * - sh; omega) (by exact_mod_cast splitLoss) pos gl ((160*Di-(160*ℓ+8*D.n0):ℕ):ℤ) (by omega) (by clear * - quarter;omega) (by clear * - subloss;omega) (by clear * - subcap;omega) (by clear * - tail;omega) (by clear * - bad66;split_ifs at * <;> omega)
 obtain ⟨tlo,thi,res,lim,time⟩:=cash
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_,.inl rfl⟩,?_,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨by clear * - tlo;omega,by exact_mod_cast thi,by decide,by decide,by decide,by decide,by clear * - tlo;omega⟩
 ·rw[dsH,natDegree_one,u9D]
  rw[dsH,natDegree_one,u9D] at db79
  clear * - res db79
  omega
 ·rw[natDegree_one,u9D];exact_mod_cast lim
 ·rw[natDegree_one,u9D];exact_mod_cast time
 ·rw[dsH,natDegree_one,u9D] at db79
  clear * - res db79
  omega
 ·obtain ⟨j,MS⟩:=u8O ((cost D:ℤ)+Di) (320963) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 Di 0 0 (by refine ⟨by decide,?_⟩;simpa only [mul_zero,add_zero,zero_add,sub_zero] using blend)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using MS⟩
 unfold ezD
 simp only[mul_zero,add_zero]
 obtain ⟨g13,g14,g15⟩:=gate
 refine ⟨by exact_mod_cast g13,?_,by exact_mod_cast g15⟩
 by_cases zg:160*Di-(160*ℓ+8*D.n0)=0 <;>
  simp only[zg,Int.natCast_eq_zero,if_pos,if_neg] at g14 ⊢ <;> exact_mod_cast g14
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainPrice60

section UnitPlainClose60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:pX D}
local notation "τ" => (fun y:K=>φ (P y))
include N NL in
theorem lNI {Di:ℕ} (sloss:Di≤D.n0) (quarter:4*ℓ≤D.n0+300)
 (ct:adH D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981≤(uff D (P y) 1 1).card+(ℓ+2560))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (avK:∀y∈U,1476421≤(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+Di+Df D 1)
 (many:59000000000≤U.card)
 (ok:bdu s 1 1 1 0 0 ℓ) (extra:5124447629+41100*D.n3+5100*(off s).card+212144*ℓ+1500*(ME.aO7 D).card < 21453*cost D+21906*D.n1+25106*D.n0)
 (t:DF s) (fc:t.C0.derivative=0)
 (pr:uu9 (cost D+Di) (320963) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 Di 0 0):
 ∃ (V:Finset RatK) (A a:BiPoly K) (_:aCE d D.f1 D.f0 A a 1300 V)
    (k:ah3 D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
    aZq D 1 1 1 Di k.P k.Q∧k.bAh Di ((((160*Di-(160*ℓ+8*D.n0)):ℕ):ℝ) / 20):=by
 obtain ⟨V,sv,num,A,a,recov,ad,bd⟩:=djC N NL ct cap inj deg graph fits many ok extra
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 have taginj:=hTw inj
 obtain ⟨Y₀,ys,cy,ys'⟩:=KT taginj (ts.trans sv)
 have large:72000000≤Y₀.card:=by omega
 let R:=fun i:↥Y₀=>μ (P i)
 let S:=fun _:↥Y₀=>μ (1*1:K[X])
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S i)
 have sn (i:↥Y₀):S i=1:=by simp[S]
 have up (i:↥Y₀):
    y i=awl K L (φ (P i)) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   eyP (p:=P i) (q:=1*1) N NL (by simp) (by simp) (fvj N (graph i (ys i.property))).1
    (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.LS.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.ac8.thi
 obtain ⟨c⟩:=f3C gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
   (show 1048575≤1048575+0 from le_rfl)
   (show cost D+2≤380802 from Nat.add_le_add_right tu 2)
 have qn (i:↥Y₀):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Y₀):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Y₀):(R i).natDegree≤1048575+0+(S i).natDegree:=
   ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
   intro i j e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (taginj (ys i.property) (ys j.property) ((awl K L).injective e))
 have sh:=c.assemble recov.LS.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=eir D
 obtain ⟨tp,LS⟩:=fwG D
 have costs:=ehC (r:=1) (U:=1) ct cap t fc tp LS (eiN D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have gr:=hOc inj deg graph fits
 obtain ⟨h,_⟩:=hNA (limit:=0) (OT:=cost D+Di) (kO:=320963) (ℓ:=Di) NL gr ct s cap (fun _ _=>isCoprime_one_left)
    (fun _ _=>le_rfl) ys large (fun j hj=>by
      rw[one_mul]
      obtain ⟨A,sz,gap,inc⟩:=(mass j (ys hj)).2
      have paid:=hNr D A sz cap gap
      have part:(∑i∈A,uma D i)≤∑i∈uff D (P j) 1 1,uma D i:=by
       let good:=A.filter fun i=>D.k i≠0
       have eq:(∑i∈good,uma D i)=∑i∈A,uma D i:=by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi outside
        have k:D.k i=0:=by by_contra h;exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp[uma,k]
       rw[←eq]
       exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      clear * - paid part
      omega) costs
    (by rw[natDegree_one,u9D,dsH];exact pr) ok.ac8 c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=f4k gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575≤1048575+0 from le_rfl)
    (show cost D≤380802 from tu.trans (by decide))
 have sh':=v.assemble recov.LS.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree≤v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=gaa t ct recov e
 have hc:=(fnp ct 0).2.2.1
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply dC9 (qn i) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←urU]
   exact (_root_.map_ne_zero _).mpr (fvj N (graph i (ys i.property))).2
 have splitT (i:↥Y₀):bNw (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
   rw[sn i]
   exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have aJH (i:↥Y₀):cvA D 1 (R i) (S i):=by
   exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
    isCoprime_one_left ((avK i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left sloss _) _))
 have j:aZq D 1 1 1 Di R S:=by
   have OY:∃G:L[X],G∣μ 1∧G∣μ (EuclideanDomain.gcd 1 (D.gj 0))∧
      C ((μ 1)^4*G)∣(D.f1.map μ).scaleRoots (μ 1)∧∀i,∃C₀ M:L[X],IsCoprime (μ 1) C₀∧IsCoprime (μ 1) M ∧
      C₀^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
     rw[map_one]
     exact ⟨1,one_dvd _,one_dvd _,by simp,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
   refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,dvd_refl _,OY,fun i=>by rw[map_one];exact one_dvd _⟩
   ·intro i
    have sig:=hSp (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
      isCoprime_one_left (avK i (ys i.property))
    simp only[anH,target_eq,u0n]
    exact sig
   ·intro i;rw[map_one];exact isCoprime_one_left
   ·intro i j;rw[map_one];exact one_dvd _
   intro i
   rw[map_one]
   exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 have sq77:v.e=14→∃Q:L[X],(A.map μ).coeff 14=Q^2:=by
  intro BO
  apply Gy.Od.ufD.b2p
  have fd:=(natDegree_map_eq_of_injective mi _).symm.trans_le ct.fc
  have ad:=(natDegree_map_eq_of_injective mi _).symm.trans v.gd
  rw[coeff_map,coe_mapRingHom,derivative_map,Gy.fRp recov.LS D.uhq fd (e.trans BO.le) ad,Polynomial.map_zero]
 let k:ah3 D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ):=⟨Y₀,by omega,R,S,v,⟨sh',ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
    (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,aJH,splitT,
    one_ne_zero,ct,cap,sq77⟩
 refine ⟨V,A,a,recov,k,j,?_⟩
 by_cases l:160*Di≤160*ℓ+8*D.n0
 ·exact Or.inl (by rw[Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_div])
 right
 refine ⟨⟨rfl,?_⟩,ℓ,?_,?_⟩
 ·intro n nk i h
  change anH R S (ugi.target D) (bdU D) (some (DJ n)) i=1 at h
  have hit:(μ (P i)).eval (DJ n)=ι (D.y n):=by
   by_contra jR; rw[anH,sn i,ugi.target_eq,eval_one,mul_one] at h;change (if (μ (P i)).eval (DJ n)=ι (D.y n) then bdU D (DJ n) else 0)=1 at h;rw[if_neg jR] at h;exact Nat.zero_ne_one h
  change agb 1048575 (4*1048575+cost D) 4 (D.f1.map μ) R S (some (DJ n)) i=0
  have yes:=lPo ct (P i) (graph i (ys i.property)).1 n nk hit
  simpa only [agb,Push.up,Push.dn,sn,R] using yes
 ·rw [Nat.cast_sub (by omega)]
  push_cast
  have q:(4:ℝ)*ℓ≤D.n0+300:=by exact_mod_cast quarter
  linarith only[]
 intro i
 have s0:=l3j (D:=D) (P i) ℓ (fits i (ys i.property))
 change (1476421:ℝ)-ℓ≤∑j:I,((anH R S (ugi.target D) (arA D 1) (some (DJ j)) i:ℝ)+
   (anH R S (ugi.target D) (bdU D) (some (DJ j)) i:ℝ))
 simpa only [anH,sn,R] using s0
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push ugi HE.Iu.NO.Equiv
open jZ uhr HE.Iu.NO.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:pX D}
local notation "τ" => (fun y:K=>φ (P y))
theorem ljo {Di:ℕ} (sloss:Di≤u0P D) (δ:ℤ) (pos:0≤δ) (gl:2*(Di:ℤ)≤(D.n0:ℤ)+δ)
 (ct:adH D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981≤(uff D (P y) 1 1).card+(ℓ+2560))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (avK:∀y∈U,1476421≤(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+Di+Df D 1)
 (many:59000000000≤U.card)
 (input:ui1 s) (le:ℓ≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (subloss:4*(ℓ:ℤ)+δ≤D.n0+300) (subcap:2*(ℓ:ℤ)+δ≤D.n0)
 (jR:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+(if 117800≤((D.n0:ℤ)+D.n1+D.n3) then 110000000000 else 0)+1600000000*δ≤351792028000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,extra,pr,gate⟩:=utq ct input le half quarter sloss δ pos gl subloss subcap jR
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=Gj.us7 K
 obtain ⟨dL,NL⟩:=Gj.us7 L
 obtain ⟨V,A,a,recov,k,sd,gift⟩:=lNI N NL (sloss.trans (fqQ D)) quarter ct cap inj deg graph fits mass avK many ok extra t fc pr
 obtain ⟨H,M⟩:=eir D
 obtain ⟨tp,LS⟩:=fwG D
 exact k.k3Y (limit:=0) NL gift sd (fun he=>ah3.egf k t recov he)
  t fc tp LS (eiN D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.ac8
  (by rw[u9D];exact pr.1) (Nat.zero_le _)
  (by rw[natDegree_one,u9D,dsH];exact gate)
theorem lKh (ct:adH D) (cap:∀i,D.k i≤3)
 (input:ui1 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (C₀:Finset I) (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card) (subHalf:2*ℓ≤C₀.card) (sm:C₀.card≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤C₀.card+300)
 (fits:∀y∈U,1478981≤((uff D (P y) 1 1)\C₀).card+(ℓ+2560))
 (signal:∀y∈U,uzw D (uff D (P y) 1 1))
 (many:59000000000≤U.card):
 351792028000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-((D.n0:ℤ)-C₀.card)≤132 then 4400000000000 else 4300000000000):ℤ)+(if 117800≤((D.n0:ℤ)+D.n1+D.n3) then 110000000000 else 0)+1600000000*((D.n0:ℤ)-C₀.card):=by
 have n:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[←nc]
 -- Keep the count of omitted zero-order GA in the scalar cqm.
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:Z₀.card=D.n0:=by unfold n0; rfl
 have inside:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(Z₀ \ C₀).card=D.n0-C₀.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let Di:=min (u0P D) (ℓ+(D.n0-C₀.card))
 have sloss:Di≤u0P D:=min_le_left _ _
 have gl:2*(Di:ℤ)≤(D.n0:ℤ)+((D.n0:ℤ)-C₀.card):=by
  have k:Di≤ℓ+(D.n0-C₀.card):=min_le_right _ _
  clear * - k subHalf sm
  omega
 have aeh (y:K) (hy:y∈U):
   1476421≤(uff D (P y) 1 1 \ Z₀).card+Di:=by
  let A:=uff D (P y) 1 1
  have cover:A \ C₀⊆(A \ Z₀)∪(Z₀ \ C₀):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈Z₀
   · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1478981≤(A \ C₀).card+(ℓ+2560):=fits y hy
  have k:1476421≤(A \ Z₀).card+u0P D:=(signal y hy).1
  change 1476421≤(A \ Z₀).card+Di
  unfold Di
  clear * - bound h k
  omega
 exact lt_of_not_ge (ljo (ℓ:=ℓ) sloss ((D.n0:ℤ)-C₀.card) (by omega) gl ct cap inj deg graph
   (fun i hi=>(fits _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
   signal (fun y hy=>by rw[one_mul];exact (aeh y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) half (by clear * - sm quarter;omega) (by clear * - quarter;omega) (by clear * - subHalf;omega))
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainClose60

section UnitLine60
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
private theorem nwt (W T w i:ℕ) (h:i≤T):
 W*T+w*i*i≤ (W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W≤ W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[←mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem aoy (W T w d:ℕ) (h:d≤T):
 (d+1)*(6*W*T+w*d*(2*d+1))≤
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=nwt W T w (d+1) h
  nlinarith only[a,b]
theorem a2m (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))≤
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact aoy _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem iOU (a:ℕ):a≤5*scale a:=by unfold scale;omega
theorem iBn (a:ℕ) (h:10000≤a∧5∣a):
 2500000*(scale a*(scale a+1))≤100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659389*1000000000000+1000478*F+3108241040000000*n+
  10000123080000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def cAe (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,362279250,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 bnx:r≤k
 extra:k≤11798
 many:reg+n3≤2097152
 joint1:j≤n1
 manyB:2074000≤reg+n3
 defic:level F n j r reg n3+2950*n+10050*(n1-j)≤14100*1476421+310000000
theorem bdw {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem k3Q (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=level F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r ∧
 10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
/-- The level already controls the number of active GA. -/
theorem hKb {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):
 F≤10660000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(k3Q F n j r reg n3 many).2
 omega
theorem ir8 {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(362279250+1)*100050*F+
    2500000*((3*(362279250+1)*11150*11151-11149*11150*11151)*n+
             (3*(362279250+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575)<
 Fintype.card (Col (cAe F n j r reg n3)):=by
 have c:=a2m (cAe F n j r reg n3)
 simp only[cAe] at c ⊢
 have ac8:=hKb h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyB,h9⟩
 obtain ⟨_,hhi⟩:=k3Q F n j r reg n3 h56
 have auZ:1048575*2790≤level F n j r reg n3+362279250*r+20000*k+1:=by linarith only[a,hhi]
 have mw:=u2u 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575 auZ
 linarith only[c,mw,a,hhi,h4,ac8,manyB,h1,show r≤11798 by omega,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ LG
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] jF
variable {D:kA}
set_option maxHeartbeats 2000000
open ubr
def dhj (D:kA):Prop :=
 351792028000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      4300000000000+20000000*(aK8 D 1 1 1:ℤ)+1000*ME.UM.aLD D 1 1 1 0 D.n0 8
def f6Q (D:kA):Prop := dhj D ∨ fmO D
def u9v:Prop :=
 ∀{D:kA} {s:pX D},unx s → f6Q D
def ecD (D:kA) (c:ℕ):Prop :=
 351792028000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ c≤132 then 4400000000000 else 4300000000000):ℤ)+(if 117800≤((D.n0:ℤ)+D.n1+D.n3) then 110000000000 else 0)+1600000000*((D.n0:ℤ)-c)+20000000*(aK8 D 1 1 1:ℤ)
theorem aTr.lJ9 (ar:aTr D) (l c:ℕ) (ps:dhj D ∨ ecD D c) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:u1b a B) (buy:uxU a l c):
  ∃s:ℤ,ME.UM.ehr D (2*(l+2560)) s (B-8501) ∧
   ME.UM.rate D 1 1 1 0 (l+2560) s c:=by
 obtain ⟨_,ll,cc,ia⟩:=buy
 have ht:=ar.cash80
 have hx:uhK D 0=0:=by unfold uhK;omega
 have exc:=ar.exc
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold ME.UM.ehr ME.UM.jR ME.UM.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=aGG D
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 obtain ⟨ub,dec⟩:=fJJ D c sm
 rcases ps with ps|ps
 · unfold dhj at ps
   clear * - ps ka sm ia dec ub
   split_ifs at ka <;> omega
 unfold ecD at ps
 clear * - ps ka sm ia dec ub cc
 split_ifs at ps ka <;> omega
theorem egd (gprice:u9v) {D:kA} (ct:adH D) (cap:∀i,D.k i≤3) (rt:dhm D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1478981≤((uff D (P y) 1 1)\C).card+(l+2560))
  (signal:∀y∈U,uzw D (uff D (P y) 1 1))
  (sm:C.card≤D.n0) (B:ℕ) (ok:uvC l C.card B):
  U.card≤B:=by
 obtain ⟨⟨b₀,leB,a,tk,buy⟩,ofr⟩:=ok
 by_cases aYZ:fmO D
 ·obtain ⟨s,q,ok⟩:=m09 l C.card aYZ sm (ofr (by have := aYZ.2.1;omega))
  have minB:=tk.1
  exact (lZa ct cap U P inj deg graph _ (by omega) C loC fits _ _ q ok sm).trans (by omega)
 have minB:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:aTr D∧(dhj D ∨ ecD D C.card):=by
  rcases side with t|t
  ·exact ⟨aTr.g47 t.1 t.2,Or.inl ((gprice t).resolve_right aYZ)⟩
  refine ⟨aTr.dRQ t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=urt.lKh (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold ecD
  clear * - p
  split_ifs at * <;> omega
 obtain ⟨s',q,b⟩:=pair.1.lJ9 l C.card pair.2 sm tk buy
 refine le_trans (lY8 ct cap U P inj deg graph _ C loC fits _ _ q b sm (by omega)) ?_
 omega
theorem mlS (gprice:u9v):hEm:=by
 intro u g U P Az low abl many gap63 akD
 have cap:g.WF≤5677590:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=akD j hj
  have ar:aTr d.D:=by
   rcases t with t|t
   ·exact aTr.g47 t.1 t.2
   exact aTr.dRQ t
  have ht:=ar.cap
  unfold TK.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=TK.fnN g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=akD z hz
 have ct:=TK.fnJ d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1478981≤((uff d.D (P y) 1 1)\(∅:Finset I)).card+2560:=by
  obtain ⟨e,_,_⟩:=akD y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.aed.trans ((abl z y).trans e.aed.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold kA.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold kA.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.u0K⟩
   have h:=ugW.dhy e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476421≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=akD y (sub hy)
  refine fqR d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=egd gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ (ei5 (by simp) (by simp) (by simp))
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix Di:ℕ}
section
open ucl
noncomputable def ukt (D:kA) (r t u:K[X]):ℕ:=
 aK8 D r t u+(u.natDegree+9*t.natDegree)
def upa (D:kA) (r t u:K[X]) (i:ℕ):Prop :=
 aS2 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ukG t) (ME.UM.aRh D r (t^2*u) t).card ∧
 ((D.n0:ℚ)+D.n1+D.n3≤24100 ∧ (D.n0:ℚ)+D.n1≤20272 ∧
 ((D.W_F:ℚ)-5242874)+3*((D.n0:ℚ)+D.n1)≤348200 ∧
 3*((D.W_F:ℚ)-5242874)+5*((D.n0:ℚ)+D.n1)+4*i≤1048577)
def eiw (t n m v db dt du ix back j l g:ℤ):Prop:=
   1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∧
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0
def fmH (t n m v db dt du ix back j l g:ℤ):Prop:=
   1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∧
   -1796451190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0
def fmF (t n m v db dt du ix back j l g:ℤ):Prop:=
   1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∧
   -1711386633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem upa.aoM (ac:upa D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=by
 exact ⟨by exact_mod_cast ac.1.span,by exact_mod_cast ac.1.few⟩
theorem erp (D:kA):
 ((ME.UM.aLD D 1 1 1 0 D.n0 8:ℤ):ℚ)=
 aft ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 (aK8 D 1 1 1):=by
 have hz:Df D 1=0:=by simp[Df]
 unfold ME.UM.aLD
 simp only[ME.UM.btB,ME.UM.bGv,ME.UM.bGw,if_true,if_false,if_neg (show ¬((8:ℤ)=11 ∧ 42000<ME.UM.jR D) by omega),if_pos (show (8:ℤ)=8 from rfl),hz,natDegree_one,aft,if_neg (by decide:(11:ℤ)≠8),if_pos (show (11:ℤ)=11 from rfl),if_neg (by decide:(19:ℤ)≠8),if_neg (by decide:(19:ℤ)≠11),if_neg (by decide:(19:ℤ)≠22),if_neg (by decide:(19:ℤ)≠26),if_neg (by decide:(19:ℤ)≠31),if_neg (by decide:(8:ℤ)≠19),if_neg (by decide:(11:ℤ)≠19),if_pos rfl,true_and,eq_self]
 try simp only[Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 refine congrArg₂ (max : ℚ→ℚ→ℚ) (congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_) ?_ <;> ring
theorem upa.paid (ac:upa D 1 1 1 0):f6Q D:=by
 have p:=ac.1.unit (by simp) (by simp) (by simp) rfl
 by_cases aLc:uwb D≤0
 ·left
  unfold dhj
  unfold uwb at aLc
  omega
 right
 refine ⟨lt_of_not_ge aLc,?_⟩
 simp only[ukt,natDegree_one,mul_zero,add_zero,Nat.sub_zero] at p
 rcases p with h|⟨size,lo,hi⟩
 ·exfalso
  apply aLc
  unfold uwb
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[erp]
  linarith only[h]
 unfold uwb
 refine ⟨by exact_mod_cast size,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[erp]
  linarith only[lo]
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast;rw[erp]
 linarith only[hi]
structure ctq (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  eiw ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g
theorem ctq.aoM (ac:ctq D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
structure cts (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmH ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g
theorem cts.aoM (ac:cts D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
structure ctr (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmF ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g
theorem ctr.aoM (ac:ctr D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM

def fmI (t n m v db dt du ix back j l g:ℤ):Prop:=
   1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∧
   -1969287410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j≤0
structure ctt (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmI ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g
theorem ctt.aoM (ac:ctt D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
def fmJ (t n m v db dt du ix back j l g:ℤ):Prop:=
   1126429950107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∧
   -2055200449892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0
structure ctu (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmJ ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u+14*(ME.UM.aRh D r (t^2*u) t).card) (Df D t) l g
theorem ctu.aoM (ac:ctu D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nT2 (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -2055200449892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0:=by
 linarith

def fmM (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1143611108699520-3561182000*t-98640400*(back+lI)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∧
   -1897992771300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0
structure ctw (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmM ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem ctw.aoM (ac:ctw D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nT4 (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (jm:j≤m) (backroom:du+9*dt≤back)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1897992771300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0:=by
 linarith

def fmN (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1164022000809984-3629052800*t-97132160*(back+lI)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 ∧
   -1877922927190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0
structure cty (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmN ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem cty.aoM (ac:cty D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nT5 (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt) (jm:j≤m)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1877922927190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0:=by
 linarith

def eza (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1218393266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*lI<0 ∧
   -1969294333155712+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j≤0
structure crH (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  eza ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem crH.aoM (ac:crH D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nwy (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1969294333155712+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j≤0:=by
 linarith

def ezb (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1304048806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*lI<0 ∧
   -1796467393303168+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j≤0
structure crI (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  ezb ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem crI.aoM (ac:crI D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nwz (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1796467393303168+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j≤0:=by
 linarith

def ezc (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1218386156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*lI<0 ∧
   -1969301443889792+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j≤0
structure crJ (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  ezc ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem crJ.aoM (ac:crJ D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nwA (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1969301443889792+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j≤0:=by
 linarith

def uAZP81A (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   526863593303040-1628633200*t+61409425*n-1230508682*m+1937284255*v-4876281552*db-2112856640*dt+1681330240*du-4215763200*ix-52697040*back-8015924353*j-7500000000*l+11112000000*g-48381776*lI<0 ∧
   -1042988406696960+2371366800*t+4561409425*n+10769491318*m+3537284255*v-4876281552*db-4531945440*dt-2318669760*du+5269704000*ix-52697040*back+10584075647*j≤0
structure AccountH7481A (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81A ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481A.aoM (ac:AccountH7481A D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81A (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1042988406696960+2371366800*t+4561409425*n+10769491318*m+3537284255*v-4876281552*db-4531945440*dt-2318669760*du+5269704000*ix-52697040*back+10584075647*j≤0:=by
 linarith

def uAZP81B (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1027619107978880-3167550800*t+1981769449*n-2207040468*m+3750798825*v-10500196192*db-4456980160*dt+3274938560*du-8591020800*ix-107387760*back-15709058375*j-18000000000*l+26668000000*g-95567344*lI<0 ∧
   -2112084892021120+4832449200*t+7981769449*n+21792959532*m+6950798825*v-10500196192*db-9235347360*dt-4725061440*du+10738776000*ix-107387760*back+22290941625*j≤0
structure AccountH7481B (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81B ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481B.aoM (ac:AccountH7481B D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81B (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -2112084892021120+4832449200*t+7981769449*n+21792959532*m+6950798825*v-10500196192*db-9235347360*dt-4725061440*du+10738776000*ix-107387760*back+22290941625*j≤0:=by
 linarith

def uAZP81C (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1195381090277760-3731865200*t-1093745621*n-3807355912*m+4628814687*v-8546057240*db-3002303040*dt+3826712640*du-7587795200*ix-94847440*back-17373005441*j-14000000000*l+20744000000*g-103091536*lI<0 ∧
   -1944322909722240+4268134800*t+8906254379*n+20192644088*m+12228814687*v-8546057240*db-8156879840*dt-4173287360*du+9484744000*ix-94847440*back+15026994559*j≤0
structure AccountH7481C (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81C ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481C.aoM (ac:AccountH7481C D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81C (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1944322909722240+4268134800*t+8906254379*n+20192644088*m+12228814687*v-8546057240*db-8156879840*dt-4173287360*du+9484744000*ix-94847440*back+15026994559*j≤0:=by
 linarith

def uAZP81D (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   275889038442560-856694000*t+291101415*n-735468945*m+1076094601*v-2456394780*db-947188800*dt+882100800*du-2032544000*ix-25406800*back-4146153143*j-4300000000*l+6371000000*g-24755920*lI<0 ∧
   -509036961557440+1143306000*t+1991101415*n+5264531055*m+2976094601*v-2456394780*db-2184984800*dt-1117899200*du+2540680000*ix-25406800*back+4753846857*j≤0
structure AccountH7481D (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81D ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481D.aoM (ac:AccountH7481D D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81D (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -509036961557440+1143306000*t+1991101415*n+5264531055*m+2976094601*v-2456394780*db-2184984800*dt-1117899200*du+2540680000*ix-25406800*back+4753846857*j≤0:=by
 linarith

def uAZP81E (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   293325192091520-914902400*t+814440239*n-900470219*m+1137862664*v-2409836555*db-797140480*dt+939015680*du-1929062400*ix-24113280*back-4303349527*j-5250000000*l+7778000000*g-25532032*lI<0 ∧
   -491600807908480+1085097600*t+1564440239*n+5099529781*m+3037862664*v-2409836555*db-2073742080*dt-1060984320*du+2411328000*ix-24113280*back+3996650473*j≤0
structure AccountH7481E (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81E ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481E.aoM (ac:AccountH7481E D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81E (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -491600807908480+1085097600*t+1564440239*n+5099529781*m+3037862664*v-2409836555*db-2073742080*dt-1060984320*du+2411328000*ix-24113280*back+3996650473*j≤0:=by
 linarith

def uAZP81F (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1103600611334272-3426772400*t-664058329*n-2941879720*m+4304389483*v-9156942448*db-3788764480*dt+3528399680*du-8130182400*ix-101627280*back-16584600013*j-14000000000*l+20744000000*g-99023632*lI<0 ∧
   -2036103388665728+4573227600*t+9335941671*n+21058120280*m+11904389483*v-9156942448*db-8739946080*dt-4471600320*du+10162728000*ix-101627280*back+19015399987*j≤0
structure AccountH7481F (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81F ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481F.aoM (ac:AccountH7481F D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81F (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -2036103388665728+4573227600*t+9335941671*n+21058120280*m+11904389483*v-9156942448*db-8739946080*dt-4471600320*du+10162728000*ix-101627280*back+19015399987*j≤0:=by
 linarith

def uAZP81G (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1258329222900864-3935358800*t-2480464779*n-4384165840*m+4844725165*v-7605930548*db-2477741760*dt+4025684160*du-7226028800*ix-90325360*back-17727519511*j-12000000000*l+17780000000*g-105804784*lI<0 ∧
   -1881374777099136+4064641200*t+9519535221*n+19615834160*m+12444725165*v-7605930548*db-7767980960*dt-3974315840*du+9032536000*ix-90325360*back+12272480489*j≤0
structure AccountH7481G (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81G ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481G.aoM (ac:AccountH7481G D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81G (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1881374777099136+4064641200*t+9519535221*n+19615834160*m+12444725165*v-7605930548*db-7767980960*dt-3974315840*du+9032536000*ix-90325360*back+12272480489*j≤0:=by
 linarith

def uAZP81H (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   629136559958272-1967681200*t+248883105*n-2192080778*m+2422356859*v-4366440162*db-1238866240*dt+2012843840*du-3613011200*ix-45162640*back-8863771061*j-8600000000*l+12742000000*g-52902416*lI<0 ∧
   -940715440041728+2032318800*t+3648883105*n+9807919222*m+6222356859*v-4366440162*db-3883987040*dt-1987156160*du+4516264000*ix-45162640*back+6136228939*j≤0
structure AccountH7481H (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81H ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481H.aoM (ac:AccountH7481H D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81H (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -940715440041728+2032318800*t+3648883105*n+9807919222*m+6222356859*v-4366440162*db-3883987040*dt-1987156160*du+4516264000*ix-45162640*back+6136228939*j≤0:=by
 linarith

def uAZP81I (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1307395804758144-4090648400*t-3562281163*n-4824471116*m+4985371337*v-8687447780*db-2077439680*dt+4177522880*du-6949958400*ix-86874480*back-17889401111*j-10400000000*l+31996000000*g-107875312*lI<0 ∧
   -1832308195241856+3909351600*t+10037718837*n+19175528884*m+10585371337*v-8687447780*db-7471205280*dt-3822477120*du+8687448000*ix-86874480*back+10110598889*j≤0
structure AccountH7481I (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  uAZP81I ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem AccountH7481I.aoM (ac:AccountH7481I D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem uCSg81I (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (i0:0 ≤ ix) (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1832308195241856+3909351600*t+10037718837*n+19175528884*m+10585371337*v-8687447780*db-7471205280*dt-3822477120*du+8687448000*ix-86874480*back+10110598889*j≤0:=by
 linarith

def ezd (t n m v db dt du ix back j l g lI:ℤ):Prop:=
   1253317887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*lI<0 ∧
   -1846400312179456+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j≤0
structure crK (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  ezd ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g (ukG t)
theorem crK.aoM (ac:crK D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nwB (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1846400312179456+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j≤0:=by
 linarith

def fmK (t n m v db dt du ix back j l g:ℤ):Prop:=
   1335600777190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 ∧
   -1853415870809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0
structure ctv (D:kA) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬ME.UM.uij D r t u i (2560+l+Df D t) g 515 →
  fmK ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (Df D t) l g
theorem ctv.aoM (ac:ctv D r t u i):
  139*r.natDegree+187*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.aoM
private theorem nT3 (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1853415870809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0:=by
 linarith

private theorem nT1 (t n m v db dt du ix back j l g:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0)
 (backroom:du+9*dt≤back) (jR:0 < -1969287410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j) (ln:0≤l) (gm:g≤db):
 1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0:=by
 linarith only[span,aoy,low,rg,n0,u0,jt,h,backroom,jR,ln,gm]

private theorem nT0 (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (jm:j≤m) (backroom:du+9*dt≤back)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1796451190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0:=by
 linarith

private theorem nTZ (t n m v db dt du ix back j:ℚ)
 (span:139*db+187*dt+90*n+183*ix≤1640000)
 (aoy:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348200) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1711386633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0:=by
 linarith

private theorem nuy (a b c d e f g h:ℚ):
 max (max a (max b (max c (max (max d (max e f)) g)))) h=
 max a (max b (max c (max (max (max d h) (max e f)) g))):=by
 ac_rfl
theorem iCY (ac:upa D r t u i):
 ((ME.UM.aOK D r t u i:ℤ):ℚ)=aNx ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (Df D t) (ME.UM.aRh D r (t^2*u) t).card:=by
 have sm:D.n0+D.n1+D.n3≤24100:=by exact_mod_cast ac.2.1
 have ba:ME.UM.jR D≤42000:=by unfold ME.UM.jR;omega
 unfold ME.UM.aOK
 rw[if_neg (not_lt_of_ge ba)]
 unfold aNx ukt
 have jm:(0:ℚ)≤D.n1-(Df D t:ℚ):=sub_nonneg.mpr (by exact_mod_cast unK D t)
 simp only[max_eq_right jm,max_eq_right (Nat.cast_nonneg (α:=ℚ) D.n3),max_eq_right (Nat.cast_nonneg (α:=ℚ) (ME.UM.aRh D r (t^2*u) t).card)]
 simp only[ME.UM.btB,ME.UM.bGw,ME.UM.cvN,if_pos rfl,if_neg (by decide:(11:ℤ)≠8),if_neg (by decide:(22:ℤ)≠8),if_neg (by decide:(26:ℤ)≠8),if_neg (by decide:(31:ℤ)≠8),if_neg (by decide:(22:ℤ)≠11),if_neg (by decide:(26:ℤ)≠11),if_neg (by decide:(31:ℤ)≠11),if_neg (by decide:(26:ℤ)≠22),if_neg (by decide:(31:ℤ)≠22),if_neg (by decide:(31:ℤ)≠26),if_neg (by decide:(16:ℤ)≠8),if_neg (by decide:(16:ℤ)≠11),if_neg (by decide:(16:ℤ)≠22),if_neg (by decide:(16:ℤ)≠26),if_neg (by decide:(16:ℤ)≠31),if_neg (by decide:(19:ℤ)≠8),if_neg (by decide:(19:ℤ)≠11),if_neg (by decide:(19:ℤ)≠22),if_neg (by decide:(19:ℤ)≠26),if_neg (by decide:(19:ℤ)≠31),if_neg (by decide:(29:ℤ)≠8),if_neg (by decide:(29:ℤ)≠11),if_neg (by decide:(29:ℤ)≠22),if_neg (by decide:(29:ℤ)≠26),if_neg (by decide:(29:ℤ)≠31),if_neg (by decide:(29:ℤ)≠19),if_neg (by decide:(16:ℤ)≠19),if_neg (by decide:(16:ℤ)≠29),Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 rw[←nuy]
 refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
 ·refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
  ·ring
  refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
  ·ring
  refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
  ·ring
  refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
  ·refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
   ·ring
   refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_ <;> ring
  ·ring
 refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
 ·ring
 refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
 ·ring
 refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
 ·ring
 refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
 ·refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_
  ·ring
  refine congrArg₂ (max : ℚ→ℚ→ℚ) ?_ ?_ <;> ring
 ·ring
set_option maxHeartbeats 14000000 in
theorem upa.mG5 (ac:upa D r t u i) (tn:t≠0) (b72:ukG t≤50*ME.UM.ce6 D t) :
 ctq D r t u i ∨ cts D r t u i ∨ ctr D r t u i ∨ ctt D r t u i ∨ ctu D r t u i ∨ ctv D r t u i ∨ ctw D r t u i ∨ cty D r t u i ∨ crH D r t u i ∨ crI D r t u i ∨ crJ D r t u i ∨ AccountH7481A D r t u i ∨ AccountH7481B D r t u i ∨ AccountH7481C D r t u i ∨ AccountH7481D D r t u i ∨ AccountH7481E D r t u i ∨ AccountH7481F D r t u i ∨ AccountH7481G D r t u i ∨ AccountH7481H D r t u i ∨ AccountH7481I D r t u i ∨ crK D r t u i:=by
 have hx0 (l g:ℕ) (no:¬ME.UM.uij D r t u i (2560+l+Df D t) g 515): -346642028000+1100000*((D.W_F:ℤ)-5242874)+20000*((ukt D r t u:ℤ)+ukG t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Df D t+ME.UM.aOK D r t u i-8100000*l+12000000*g≤0:=by
  unfold ME.UM.uij aK8 at no
  clear * - no b72
  unfold ukt aK8
  generalize ujD D r (t^2*u)-(u.natDegree+9*t.natDegree)=q1,u.natDegree=q2,t.natDegree=q3,r.natDegree=q4,Df D t=q5,ME.UM.aOK D r t u i=q6,ME.UM.ce6 D t=q7,ukG t=q8 at no b72 ⊢
  omega
 have shareWork78 (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
    (no:¬ME.UM.uij D r t u i (2560+l+Df D t) g 515):
    -346642028000+1100000*((D.W_F:ℚ)-5242874)+20000*((ukt D r t u:ℚ)+ukG t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Df D t+aNx ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (Df D t) (ME.UM.aRh D r (t^2*u) t).card-8100000*l+12000000*g≤0 ∧
    -1698485929350144+3601720800*((D.W_F:ℚ)-5242874)-80038240*(ukt D r t u:ℚ)+8753350682*(D.n0:ℚ)+34526071400*(D.n1:ℚ)+12915231162*(D.n3:ℚ)-7225152160*(r.natDegree:ℚ)-6883288640*(t.natDegree:ℚ)-3521682560*(u.natDegree:ℚ)+8003824000*(i:ℚ)-10525441118*(Df D t:ℚ)≤0:=by
  have p:=aS2.work ac.1 (Df D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[iCY ac] at h
  exact ⟨h,(p h).2⟩
 rcases ac.1.hVj (Df D t) (by positivity)
   (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t) with gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate
 ·left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold eiw
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact p2
 ·right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold fmH
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nT0 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega)) p2
 ·right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold fmF
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nTZ _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 · have work (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
     (no:¬ME.UM.uij D r t u i (2560+l+Df D t) g 515) :
     1218400189236608-3807119600*((D.W_F:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)-2173094689*(D.n0:ℚ)-3814346440*(D.n1:ℚ)+4687838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-2808313920*(t.natDegree:ℚ)+3900294720*(u.natDegree:ℚ)-7454009600*(i:ℚ)-17745870769*(Df D t:ℚ)-12200000000*(l:ℚ)+20840000000*(g:ℚ)<0 ∧
     -1698485929350144+3601720800*((D.W_F:ℚ)-5242874)-80038240*(ukt D r t u:ℚ)+8753350682*(D.n0:ℚ)+34526071400*(D.n1:ℚ)+12915231162*(D.n3:ℚ)-7225152160*(r.natDegree:ℚ)-6883288640*(t.natDegree:ℚ)-3521682560*(u.natDegree:ℚ)+8003824000*(i:ℚ)-10525441118*(Df D t:ℚ)≤0 := by
    have ⟨h,p2⟩:=shareWork78 l g lm gm no
    exact ⟨gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h,p2⟩
   by_cases fits : (-1969287410763392+4192880400*((D.W_F:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)+9626905311*(D.n0:ℚ)+38273924120*(D.n1:ℚ)+12287838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-8013060320*(t.natDegree:ℚ)-4099705280*(u.natDegree:ℚ)+9317512000*(i:ℚ)-4234141329*(Df D t:ℚ) ≤ 0)
   · right; right; right; left
     refine ⟨ac,?_⟩
     intro _ l g lm gm no
     unfold fmI
     exact ⟨(Int.cast_lt (R:=ℚ)).mp (by push_cast;exact (work l g lm gm no).1),
            (Int.cast_le (R:=ℚ)).mp (by push_cast;exact fits)⟩
   · left
     refine ⟨ac,?_⟩
     intro _ l g lm gm no
     have p2:=(work l g lm gm no).2
     unfold eiw
     refine ⟨?_,?_⟩
     · apply (Int.cast_lt (R:=ℚ)).mp
       push_cast
       exact nT1 _ _ _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
         (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
         (by positivity) (by exact_mod_cast ulf D tn) p2
         (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega))
         (lt_of_not_ge fits) (by positivity) (by exact_mod_cast gm)
     · apply (Int.cast_le (R:=ℚ)).mp
       push_cast
       exact p2
 ·right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold fmJ
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   have dgB:=nT2 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (Df D t) ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
   linarith only[dgB,Nat.cast_nonneg (α:=ℚ) (ME.UM.aRh D r (t^2*u) t).card]
 ·right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold fmK
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nT3 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold fmM
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nT4 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega)) p2
 ·right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold fmN
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nT5 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t) p2
 ·right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold eza
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nwy _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold ezb
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nwz _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold ezc
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nwA _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81A
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81A _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81B
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81B _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81C
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81C _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81D
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81D _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81E
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81E _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81F
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81F _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81G
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81G _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81H
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81H _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold uAZP81I
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg81I _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by positivity) p2
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have ⟨h,p2⟩:=shareWork78 l g lm gm no
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  unfold ezd
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact nwB _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
end
section
open ug2
section
theorem lvI {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:eiw ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix≤1640000) (few:n≤15000) (large:2074000≤reg+v)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+40500*1476421+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg v m ∧
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=k3Q F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)≤14100*1476421+310000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476421+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace KA
variable (a:KA)
def blq (k:List L):=a.d.keys.filter fun j=>j.length<k.length ∧
 ∀P:L[X],aiG k P→aiG j P
def UD (k:List L):=scale (a.d.wt k)
def aGm (y:K):=a.d.keys.filter (a.af0 y)
def ugd (y:K):=∑j∈a.aGm y,a.UD j
theorem iXH {y:K} {k:List L} (h:a.af0 y k):
 (a.aGm y).filter (fun j=>j.length<k.length)=a.blq k:=by
 ext i
 simp only[aGm,blq,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem fTD {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.af0 i k) (g:a.af0 j k):
 (a.blq k).card+1≤a.cnt i j:=by
 rw[←Finset.card_insert_of_notMem (a:=k) (by simp[blq])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem uoA (x:L):a.blq [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem bsR (y:K):a.OT y≤5*a.ugd y:=by
 rw[points,ugd,aGm,←Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>iOU _
theorem bmh {y:K} (h:a.cnt y y≤0):a.ugd y=0:=by
 have g:a.aGm y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.fTD m s s
  omega
 simp only[ugd,g,Finset.sum_empty]
def uf3 (t:ℕ):=∑j∈a.d.keys,Fintype.card (aak (a.UD j) t)
theorem bcV (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (aak (a.UD j) t))≤3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (aak (a.UD j) t)≤3*(t+1)*(a.UD j*(a.UD j+1)):=by
  have:=bEM (a.UD j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (aak (a.UD j) t))
     ≤ 2500000*(3*(t+1)*(a.UD j*(a.UD j+1))):=Nat.mul_le_mul_left _ h1
   _ = 3*(t+1)*(2500000*(a.UD j*(a.UD j+1))):=by ring
   _ ≤ 3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (iBn _ (a.d.unit j hj))
   _ = 3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem fT2 (t:ℕ):2500000*(6*a.uf3 t)≤3*(t+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.bcV t hj
theorem mq2 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.bcV 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.UD k=14100:=by unfold UD scale;rw[hw]
 have htri:=uk8 14100 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem mqc {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.bcV 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.UD k=20000:=by unfold UD scale;rw[hw]
 have htri:=uk8 20000 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
def ulr (v:Option L) (f g:List L→ L[X]) (k:List L):avg L:=
 ⟨v,f k,g k,(a.blq k).card,∑j∈a.blq k,a.UD j,a.UD k⟩
theorem bti {b:Box} (v:Option L) (f g:List L→ L[X]) (c:Col b→ L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.ulr v f g k).atZ z)
    (a.blq k).card (∑j∈a.blq k,a.UD j) (a.UD k))
 (hit:∀k∈a.d.keys,a.af0 i k→(X:L[X])^((a.blq k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.ugd i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.aGm i).card)
 apply ug2.path a.UD List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.aGm i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.iXH s]
 exact ⟨ok _ m,hit _ m s⟩
end KA
namespace ME.UM
variable {M:Finset L} {Z₀:Finset I} (b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
def Nq (D:kA) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
def uko (D:kA):Finset I:=
 Finset.univ.filter fun i=> D.k i=3
def ugf (D:kA) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)≠0
theorem uv0 (D:kA) (t:K[X]):(ugf D t).card+Df D t=D.n1:=by
 unfold ugf Df kA.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
   (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev btt (M:Finset L):Type:=
 (Σ v:MA M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ Nq D t)
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def usy (M:Finset L):b.btt M→avg L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11150)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem li7 (M:Finset L):
 ug2.aqR 362279250 (b.usy f h u₀ u₁ M)=
   (∑v∈MA M,(b.d v).uf3 362279250)+
   Z₀.card*Fintype.card (aak 11150 362279250)+
   Df D t*Fintype.card (aak 20000 362279250):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M) (y:(b.d x.val).d.keys),(b.usy f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.usy f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.usy f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.d x_1.val).UD x_2.val) 362279250))=
   ∑v∈MA M,(b.d v).uf3 362279250:=by
  rw[←Finset.sum_coe_sort (MA M) (fun v=>(b.d v).uf3 362279250)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.d i.val).UD k) 362279250))
 rw[hL]
include w
theorem jb7 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈MA M,(b.d v).uf3 362279250))+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
  3*(362279250+1)*100050*b.ac8 M:=by
 let Creg:=3*(362279250+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(362279250+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆MA M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆MA M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have ckf:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=aer (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>aer (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko kA.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>aer (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈MA M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈MA M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈MA M,(b.d v).uf3 362279250))+Creg*(regular D).card+C3*D.n3≤_
 rw[ac8,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.HO i hi
  exact (b.d _).mq2 mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.alK i (cl i (by omega))).1 hk3
   exact (b.d _).mqc mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).fT2 362279250
theorem utq (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:Range (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cAe (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.usy f h u₀ u₁ M)+
  Fintype.card (auO 2790 (B.W+362279250*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply ir8 a
 dsimp only[cAe]
 rw[b.li7,zn]
 have sv:=b.jb7 w cl kcap
 have htn:=uk8 11150 362279250 (by decide)
 have htj:=uk8 20000 362279250 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(362279250+1)):=by
  calc 6*(D.n0*Fintype.card (aak 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))
      = D.n0*(6*Fintype.card (aak 11150 362279250)+(11150-1)*11150*(11150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 362279250))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(362279250+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 362279250))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 362279250)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem lYm
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.usy f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.HO i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,KA.ulr,KA.UD,KA.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem lYe
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usy f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,KA.ulr,KA.UD,KA.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem lX6
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050≤k∧∃j,b.usy f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine ⟨(b.d (some (x i))).UD [y D i],by unfold KA.UD scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem lXY (i:I) (hi:i∈Z₀):
 ∃j,b.usy f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem lXy (i:I) (hi:i∈Nq D t):
 ∃j,b.usy f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def ukJ (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def u5d (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).ugd i
 | some v=>(b.d (some v)).ugd i+ukJ T 11150 v+ukJ (Nq D t) 20000 v
def uks (M:Finset L):= (M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem i9v (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5d T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5d,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem lge (M:Finset L)
 (h:Range (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card≤b.ac8 M:=by
  unfold ac8
  rw[aIB]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=hKb h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
theorem u47 {T:Finset I} (cost:ℕ) (FU:Finset.univ.image x⊆M):
 (∑v∈M,ukJ T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans FU
 unfold ukJ
 rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ aer,smul_eq_mul,mul_comm]
include w in
theorem ltp (T:Finset I) (i:K):
 b.acw M i+5*(11150*T.card+20000*Df D t)≤
  5*(b.u5d T i none+∑v∈M,b.u5d T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.d v).bsR i)
 rw[←Finset.mul_sum,aIB M (fun v=>(b.d v).ugd i)] at z
 change b.acw M i≤_ at z
 simp only[u5d,Finset.sum_add_distrib,u47 _ w.FU]
 change _≤5*((b.d none).ugd i+
   ((∑v∈M,(b.d (some v)).ugd i)+11150*T.card+20000*Df D t))
 omega
def umM (A:L[X]):Option L→ L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem usx {B:Box} {c:Col B→ L} {u₀ u₁:I→ K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (hit:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (a:Rows (fiber c (some (x i)) z) ((ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[←Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit]
 simp[avg.atZ,ah9]
end
section
def uhC {F:Type} [Field F] (z:K→F) (P:K→ F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem m05 (z:K→ K) (P:K→ K[X]) (a b c:K) (v:Option L):
 umM ((uhC z P a b c).map ι) v=
 uhC (fun i=>ι (z i)) (fun i=>umM ((P i).map ι) v) a b c:=by
 cases v<;>simp only[uhC,umM,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[←map_sub C,reflect_C_mul]
theorem m04 (z:K→ L) (P:K→ L[X]) (Q:K→Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a→Q b→Q c→a≠b→(X:L[X])^n∣uhC z P a b c):
 ∃f h:L[X],∀y,Q y→(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a∧Q b∧a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=uhC z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[←mul_assoc,←map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold uhC
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem jWa (P:K[X]) (n:ℕ) (a:P≠0→P.natDegree+n≤1048575):
 (X:L[X])^n∣umM (P.map ι) none:=by
 by_cases e:P=0
 ·simp[umM,e]
 have ht:=a e
 rw[umM,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem lOV (P:K[X]) (n:ℕ) (v:L) (a:P≠0→n≤ord v P):
 (X:L[X])^n∣umM (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[umM,e]
 exact (uqU _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev bn4 (M:Finset L):=cAe (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
def fw1 (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈MA M,∀k∈(b.d v).d.keys,(b.d v).af0 i k→
 (X:L[X])^(((b.d v).blq k).card+1)∣umM A v-(f v k+C z*h v k)
structure aNg (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.fw1 f h M i z A
 sub:T⊆Z₀
 aGu:∀j∈T,D.k j=0∧(b.d (some (x j))).ugd i=0
 both:∀j∈T∪Nq D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem hOl
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.usy f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈MA M):
 (X:L[X])^(b.u5d T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.d v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.d v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5d,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).ugd i=0:=by
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem mKw (N:aJY L (b.bn4 M)) (m:N.m=2790)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bn4 M)→ L}
 (check:aq9 (b.usy f h u₀ u₁ M) c) (ok:aiJ c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (jS:G∣N.jS z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bn4 M).W<b.acw M i+5*(11150*T.card+20000*Df D t+2790*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5d T i)
  (fun x hx e=>ex x (b.i9v T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.hOl f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.hOl f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.ltp w T i
 rw[m]
 omega
end
section
def dFu (M:Finset L):Prop:=
 Range (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem dsC (a:ME D U P S r t u g ix Di) (ct:adH D)
 (pay:ctq D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476421≤good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.dFu M∧5*(b.bn4 M).W<b.acw M i+5*(11150*l+20000*Df D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 have large:2074000≤(regular D).card+D.n3:=by
  have a0:D.n0+D.n1≤20272:=by exact_mod_cast pay.base.2.2.1
  have sz:=aGG D
  omega
 refine lvI (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2 large
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 clear * - er ok
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def jlt (q:ℕ):aax:=
 ⟨true,954,11466667896,120,130,427716,9801955066,(if q=1 then 21266525810 else 37633163671),0,0⟩
theorem luB {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card≤14100*1476421+310000000)
 (k0:∀i∈z0,11150≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476421)≤310000000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)≤2950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem bap {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.dFu M) (z0:Finset I) (z0c:z0.card=D.n0) (ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*362279250)
 (wt:tG Q wY≤(b.bn4 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150≤Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050≤Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→14100≤Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY≤21500000000:=wt.trans (bdw ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+2950*z0.card+10050*(ugf D t).card≤14100*1476421+310000000:=by
  rw[z0c]
  change tG Q wY≤level _ _ _ _ _ _ at wt
  clear * - wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 7050 20000 (q*362279250) 21500000000 310000000
   (jlt q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>luB (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end UnitLine60
