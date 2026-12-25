import ProximityPrize.SubmissionBinaryLower.BlendIntake60
import ProximityPrize.SubmissionBinaryLower.BlendRoof60
set_option linter.all false


set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
theorem scaleBlend60 (N d z r G w k L budget:ℝ)
  (n:72000000≤ N) (dl:0≤ d) (du:d≤8) (sl:0≤ z) (su:z≤4*d+18)
  (rl:0≤ r) (ru:r≤7100) (wl:0≤ w) (wu:w≤1052000)
  (gl:0≤ G-d*w) (ll:0≤ L) (lu:L≤15100000) (kl:N*L≤ k)
  (win:2*(z/N)*(4*(N*G+d*(N*r))+k) ≤
    budget+(z/N)^2*(2*(N*G+d*(N*r))+k+(N-1)*(N*w+2*(N*r)))):
  2*z*(4*(G+d*r)+L) ≤
    budget+z^2*(w+2*r)+(G-d*w)/10000+150*d+200:=by
 have nn:0< N:=by linarith
 have dn:0≤ d:=by linarith
 have gn:0≤ G:=by linarith [mul_nonneg dn wl]
 have z1:0≤ z/N:=div_nonneg sl nn.le
 have z2:z/N≤2:=(div_le_iff₀ nn).mpr (by linarith)
 have f:=mul_nonneg (sub_nonneg.mpr z2) z1
 have base:2*(z/N)*(4*(N*G+d*(N*r))+N*L) ≤
    budget+(z/N)^2*(2*(N*G+d*(N*r))+N*L+N*(N*w+2*(N*r))):=by
  linarith only[win,mul_nonneg f (sub_nonneg.mpr kl),
   mul_nonneg (sq_nonneg (z/N)) (show 0≤ N*w+2*(N*r) by positivity)]
 have norm:2*z*(4*(G+d*r)+L)≤budget+z^2*(w+2*r)+(z^2/N)*(2*(G+d*r)+L):=by
  field_simp at base ⊢
  linarith only[base]
 have dec:z^2/N≤ (4*d+5)/1000000:=by
  apply (div_le_iff₀ nn).mpr
  have q:=mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)
  have h:=mul_le_mul su su sl (by positivity)
  linarith only[q,h,mul_le_mul_of_nonneg_right n (sub_nonneg.mpr dl),n,dl]
 have prod:=mul_le_mul_of_nonneg_right dec (show 0≤2*(G+d*r)+L by positivity)
 have bot:2*(G+d*r)+L≤2*(G-d*w)+32500000:=by
  linarith only[lu,mul_le_mul_of_nonneg_left (show w+r≤1059100 by linarith) dn,du]
 have end1:=mul_le_mul_of_nonneg_left bot dn
 linarith only[norm,prod,end1,bot,mul_le_mul_of_nonneg_right du gl,gl,dl]
structure Rates60 (t w r L C:ℝ):Prop where
 lo:0≤L
 hi:L+8*r≤15100000
 slope:104*w+24*t+80*r+500≤8*L
 flat:C+200+324*w+360*r<36*L+23999900
 easy:10000*C+3900000+3002801*w+2164802*r+240000*t<360200*L
 hard:100*C+39000+36321*w+32562*r+2400*t<4020*L+439*(2*w-3*t-6)
theorem choose60 {t w r L C:ℝ} (price:Rates60 t w r L C)
 (N d e G J k f:ℝ)
 (nn:72000000≤N) (dl:d=0∨1≤d) (du:d≤8)
 (fl:0≤f) (fr:f≤r) (ru:r≤7100) (wl:0≤ w) (wu:w≤1052000)
 (gl:0≤G-d*w) (em:e=2*d+14∨e=2*d+15∧2*(d*w)+2*w≤2*G+3*t+6)
 (jl:J≤2*G+13*w+3*t+5)
 (kl:N*(L+8*f)≤k)
 (win:∀s:ℝ,2*s*(4*(N*G+d*(N*f))+k)≤
    8*(e*G+d*J-d*e*w)+C+s^2*(2*(N*G+d*(N*f))+k+(N-1)*(N*w+2*(N*f)))):
 d=0∧G≤1000000:=by
 have dn:0≤d:=by rcases dl with h|h<;>linarith only[h]
 have rr:=fl.trans fr
 have ll:=price.lo
 have small (x:ℝ) (lo:0≤x) (hi:x≤18):=
   scaleBlend60 N d (4*d+x) f G w k (L+8*f) (8*(e*G+d*J-d*e*w)+C)
    nn dn du (by positivity) (by linarith) fl (fr.trans ru) wl wu gl (by positivity)
    (by linarith only[price.hi,fr]) kl (win _)
 rcases dl with dz|dl
 ·subst d
  refine ⟨rfl,?_⟩
  have el:e≤15:=by rcases em with h|⟨h,_⟩<;>linarith only[h]
  have gn:0≤G:=by linarith only[gl]
  linarith only[small 18 (by norm_num) le_rfl,price.flat,fr,mul_le_mul_of_nonneg_right el gn]
 have j0:=mul_le_mul_of_nonneg_left jl dn
 have jr:=mul_le_mul_of_nonneg_left fr dn
 exfalso
 rcases em with eq|⟨eq,bg⟩
 ·subst e
  have sl:0≤8*L-104*w-24*t-40-8*(1401/100-8)*r-150:=by linarith only[price.slope,rr]
  linarith only[small (1401/100) (by norm_num) (by norm_num),price.easy,gl,fr,jr,j0,
    mul_nonneg sl (sub_nonneg.mpr dl)]
 subst e
 have sl:0≤8*L-104*w-24*t-40-8*(161/10-8)*r-150:=by linarith only[price.slope,rr]
 linarith only[small (161/10) (by norm_num) (by norm_num),price.hard,bg,gl,fr,jr,j0,
   mul_nonneg sl (sub_nonneg.mpr dl)]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
set_option maxHeartbeats 1850000
noncomputable def minimum60 (t b u z ℓ J credit fee:ℝ):ℝ:=(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))
noncomputable def ceiling60 (t n m v i b u z J hG:ℝ):ℝ:=(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-3*u-18*z-18*i-5*J-5*hG)+121*(b+z))
def Criteria60 (credit fee t n m v b u z i J ℓ hG limit:ℕ):Prop:=
 ℓ+J≤1477540∧Rates60 t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (minimum60 t b u z ℓ J credit fee) (ceiling60 t n m v i b u z J hG)
theorem rates60 (credit fee t n m v b u z i J ℓ hG limit:ℤ) (h:ℓ+J≤1477540∧0≤(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))∧(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))+8*(b+z-limit)≤15100000∧
  104*(1048575+i)+24*t+80*(b+z-limit)+500≤8*(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))∧
  (4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-3*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))+23999900∧
  10000*(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-3*u-18*z-18*i-5*J-5*hG)+121*(b+z))+3900000+3002801*(1048575+i)+2164802*(b+z-limit)+240000*t<360200*(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))∧
  100*(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-3*u-18*z-18*i-5*J-5*hG)+121*(b+z))+39000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1477540-4*ℓ-4*J+credit-fee+11*(b+z))+439*(2*(1048575+i)-3*t-6)):
 ℓ+J≤1477540∧Rates60 t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (minimum60 t b u z ℓ J credit fee) (ceiling60 t n m v i b u z J hG):=by
 rcases h with ⟨j,a,c,d,e,f,g⟩
 unfold minimum60 ceiling60
 refine ⟨j,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast a
 ·exact_mod_cast c
 ·exact_mod_cast d
 ·exact_mod_cast e
 ·exact_mod_cast f
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators
variable {L I:Type} [Field L] [CharP L 2] [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
theorem force60 {credit fee t n m v b u z i J ℓ hG limit:ℕ}
 {g A:L[X][X]} (c:Tier (1048575+i) (t+2) g A)
 (price:Criteria60 credit fee t n m v b u z i J ℓ hG limit)
 (sz:b+z≤7100) (ix:i≤3400)
 (Q:I→ L[X]) (M:I→ℕ) (cp:ℕ) (large:72000000≤Fintype.card I)
 (dq:∀j,(Q j).natDegree+limit≤b+z)
 (signal:∀j,2*(4*1048575+t)+4*1477540+credit+8*(Q j).natDegree+11*(b+z)≤M j+2*(4*b+u+5*z)+4*(ℓ+J)+fee)
 (charge:cp+56*n+44*m+224*v+24*(2097166+12*b+3*u+18*z+18*i+5*J+5*hG)≤
    56*2097152+24*(7*t+8*(n+m)))
 (win:∀s:ℝ,2*s*(4*massV c.G c.d Q+(∑j,(M j:ℝ)))≤
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+4*(20*1048575+9*(t:ℝ)+20*i+14-((20*b+9*u+19*z:ℕ):ℝ))+
     (cp+121*((b:ℝ)+z))+s^2*(2*massV c.G c.d Q+(∑j,(M j:ℝ))+areaD (1048575+i) Q)):
 c.d=0∧c.G≤1000000:=by
 let N:ℝ:=Fintype.card I
 let f:ℝ:=(∑j,((Q j).natDegree:ℝ))/N
 have nn:72000000≤N:=by unfold N;exact_mod_cast large
 have np:0<N:=by linarith
 have fe:N*f=∑j,((Q j).natDegree:ℝ):=mul_div_cancel₀ _ np.ne'
 have s (j:I):((Q j).natDegree:ℝ)≤(b:ℝ)+z-limit:=
  le_sub_iff_add_le.mpr (by exact_mod_cast dq j)
 have fr:f≤(b:ℝ)+z-limit:=by
  apply (div_le_iff₀ np).mpr
  rw[mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _=>s j)
 have a (j:I):minimum60 t b u z ℓ J credit fee+8*((Q j).natDegree:ℝ)≤(M j:ℝ):=by
  have p:2*(4*1048575+(t:ℝ))+4*1477540+credit+8*(Q j).natDegree+11*((b:ℝ)+z)≤
    (M j:ℝ)+2*(4*(b:ℝ)+u+5*z)+4*((ℓ:ℝ)+J)+fee:=by exact_mod_cast signal j
  unfold minimum60
  linarith only[p]
 have p:N*(minimum60 t b u z ℓ J credit fee+8*f)≤∑j,(M j:ℝ):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>a j)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←fe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw[mul_add,mul_left_comm N 8]
  exact h
 have cc:4*(20*1048575+9*(t:ℝ)+20*i+14-((20*b+9*u+19*z:ℕ):ℝ))+((cp:ℝ)+121*((b:ℝ)+z))≤ceiling60 t n m v i b u z J hG:=by
  have q:(cp:ℝ)+56*n+44*m+224*v+24*(2097166+12*(b:ℝ)+3*u+18*z+18*i+5*J+5*hG)≤
    56*2097152+24*(7*(t:ℝ)+8*((n:ℝ)+m)):=by exact_mod_cast charge
  unfold ceiling60
  push_cast
  linarith only[q]
 have dj:(c.d:ℝ)=0∨1≤(c.d:ℝ):=by exact_mod_cast (by omega:c.d=0∨1≤c.d)
 have ee:(c.e:ℝ)=2*c.d+14∨(c.e:ℝ)=2*c.d+15∧2*((c.d:ℝ)*(1048575+(i:ℝ)))+2*(1048575+(i:ℝ))≤2*c.G+3*t+6:=by
  have e0:=c.low
  have e1:=c.high
  exact_mod_cast (show c.e=2*c.d+14∨c.e=2*c.d+15∧2*(c.d*(1048575+i))+2*(1048575+i)≤2*c.G+3*t+6 from
    (by by_cases h:c.e=2*c.d+15;exact Or.inr ⟨h,by have:=c.bg h;omega⟩;left;omega))
 have jl:(c.J:ℝ)≤2*c.G+13*(1048575+(i:ℝ))+3*t+5:=by
  have h:=c.le
  exact_mod_cast (show c.J≤2*c.G+13*(1048575+i)+3*t+5 by omega)
 have ru:(b:ℝ)+z-limit≤7100:=by
  have k:(b:ℝ)+z≤7100:=by exact_mod_cast sz
  linarith only[k,Nat.cast_nonneg (α:=ℝ) limit]
 have h:=choose60 price.2 N c.d c.e c.G c.J _ f nn dj (by exact_mod_cast c.dm)
   (by unfold f;positivity) fr ru (by positivity) (by exact_mod_cast (by omega:1048575+i≤1052000))
   (sub_nonneg.mpr (by exact_mod_cast c.lead)) ee jl p
 have g:=h (by
  intro s
  have y:=win s
  have y' : 2*s*(4*massV c.G c.d Q+(∑j,(M j:ℝ))) ≤
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+ceiling60 t n m v i b u z J hG+
    s^2*(2*massV c.G c.d Q+(∑j,(M j:ℝ))+areaD (1048575+i) Q) := by
    linarith only [y, cc]
  simpa only [massV, areaD, Nat.cast_add, Nat.cast_ofNat, fe] using y')
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
open B6430Wall1R
attribute [local irreducible] Ndom
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:Graph47 D U P S r t u g ix loss)
include NL a in
theorem globalBound60 {limit credit fee:ℕ} {B A:BiPoly L}
 (ct:ChartNative47 D) (s:KerD45Syzygy D) (cap:∀i,D.k i≤3)
 (clean:∀j∈U,IsCoprime (S j) D.ResY)
 (red:∀j∈U,(S j).natDegree+limit≤r.natDegree)
 (sub:U₀⊆U) (large:72000000≤U₀.card)
 (strong:∀j∈U₀,4*1477540+credit≤(∑i∈fitsProjective47 D (P j) (S j*t) t,unitFee60 D i)+4*(ℓ+Tloss47 D t)+fee)
 (costs:(∑v∈Graph47.strip44 D r t,capAt60 D v)+56*D.n0+44*D.n1+224*D.n3+
    24*(2097166+12*r.natDegree+3*u.natDegree+18*t.natDegree+18*ix+5*Tloss47 D t+
    5*(EuclideanDomain.gcd t (D.gj 0)).natDegree)≤56*2097152+24*(7*cost D+8*(D.n0+D.n1)))
 (price:Criteria60 credit fee (cost D) D.n0 D.n1 D.n3 r.natDegree u.natDegree t.natDegree ix
   (Tloss47 D t) ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit)
 (fund:Funds44 (cost D) r.natDegree t.natDegree ix)
 (c:Tier (1048575+ix) (cost D+2) B A)
 (sh:Sheet (1048575+ix) c.G c.J c.d c.e B A
   (fun j:↥U₀=>μ (P j)) (fun j:↥U₀=>μ (S j*t)))
 (eq:∀j:↥U₀,let y:=ψ (μ (P j))/ψ (μ (S j*t))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) B)^2*(V(y) (h D))^3*dL.d2 y):
 c.d=0∧c.G≤1000000:=by
 let W:=Graph47.strip44 D r t
 let R:=μ (r*t)
 have rd:R.natDegree=r.natDegree+t.natDegree:=by
  unfold R
  rw[coe_mapRingHom,natDegree_map,natDegree_mul a.rn a.tn]
 have zR:∀v∈W,R.rootMultiplicity v=0:=by
  intro v hv
  obtain ⟨_,hr,ht⟩:=Finset.mem_filter.mp hv
  apply rootMultiplicity_eq_zero
  change (μ (r*t)).eval v≠0
  rw[map_mul,eval_mul]
  exact mul_ne_zero hr ht
 have qR (v:L) (pos:0<R.rootMultiplicity v) (j:↥U₀):
    (μ (S j*t)).rootMultiplicity v≤R.rootMultiplicity v:=by
  have x:=a.base _ (sub j.property)
  have rn:R≠0:=Graph47.mapped (mul_ne_zero a.rn a.tn)
  have nv:R.eval v=0:=(rootMultiplicity_pos rn).mp pos
  have sn:(μ (S j)).eval v≠0:=by
   obtain ⟨i,k,eq⟩:=(x.2.2.2.2.2.mul_right x.2.2.2.2.1).map μ
   intro h
   have c:=congrArg (eval v) eq
   unfold R at nv
   simp only[eval_add,eval_mul,h,nv,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have nz:μ (S j*t)≠0:=Graph47.mapped (mul_ne_zero x.1 a.tn)
  rw[map_mul] at nz ⊢
  rw[rootMultiplicity_mul nz,rootMultiplicity_eq_zero (show ¬(μ (S j)).IsRoot v from sn),zero_add]
  exact (le_rootMultiplicity_iff rn).mpr ((pow_rootMultiplicity_dvd _ _).trans
    (map_dvd μ (dvd_mul_left t r)))
 have hR (j:↥U₀):R^4∣form (h D) 4 (μ (P j)) (μ (S j*t)):=by
  rw[image60 D _ _ (mul_ne_zero (a.base _ (sub j.property)).1 a.tn)]
  unfold R
  rw[←map_pow]
  apply _root_.map_dvd μ
  rw[mul_pow]
  have cop:IsCoprime (r^4) (t^4):=a.rt.pow_left.pow_right
  apply cop.mul_dvd
  ·obtain ⟨M,hm,_⟩:=a.rm _ (sub j.property)
   rw[hm,mul_assoc];exact dvd_mul_right _ _
  obtain ⟨M,hm,_⟩:=a.tm _ (sub j.property)
  rw[hm,mul_assoc];exact dvd_mul_right _ _
 have dR (j k:↥U₀):R∣μ (P j)*μ (S k*t)-μ (S j*t)*μ (P k):=by
  rw[←map_mul,←map_mul,←map_sub]
  apply _root_.map_dvd μ
  by_cases z:j=k
  ·rw[z,mul_comm (P k) (S k*t),sub_self];exact dvd_zero _
  have dv:=(a.pair _ (sub j.property) _ (sub k.property) (fun h=>z (Subtype.ext h))).2
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  convert mul_dvd_mul dv (dvd_refl t) using 1
  ring
 obtain ⟨δ,_,win⟩:=collect60 (P:=P) (Q:=fun j=>S j*t) (U:=U₀) NL ct s cap ix sh c.low c.ge eq
  W (20*r.natDegree+9*u.natDegree+19*t.natDegree) (fun _ hv j hj=>a.strip_ne44 clean hv j (sub hj)) (fun j hj=>a.graph j (sub hj))
  ((Nat.add_le_add_left (by omega) _).trans a.strip_spend44) R zR qR hR dR
 let M (j:↥U₀):=intake60 D (4*1048575+cost D+δ) W (P j) (S j*t)+11*(r.natDegree+t.natDegree)
 refine force60 c price fund.mix fund.ilo (fun j:↥U₀=>μ (S j*t)) M _ (by simpa using large)
    ?_ ?_ costs ?_
 ·intro j
  rw[coe_mapRingHom,natDegree_map,natDegree_mul (a.base _ (sub j.property)).1 a.tn]
  have:=red _ (sub j.property)
  omega
 ·intro j
  rw[coe_mapRingHom,natDegree_map]
  have k:=intake_lower60 a (sub j.property) δ (strong j j.property)
  unfold M W
  omega
 intro z
 rw[Nat.cast_sum]
 have w:=win z
 rw[rd, Nat.cast_add r.natDegree t.natDegree] at w
 exact w
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
open Projective47 (zcop zmap)
theorem thin60 (U:Finset K) (P S:K→ K[X]) (t:K[X]) (nn:t≠0)
 (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card≤ V.card+t.natDegree∧∀y∈V,IsCoprime t (P y):=by
 let roots:=(t.map ι).roots.toFinset
 let bad (x:L):=U.filter fun y=>zmap x (P y)=0
 have tn:t.map ι≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr nn
 have bound (x:L) (hx:x∈roots):(bad x).card≤1:=by
  have tx:zmap x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have a:=((zcop _ _).mp (pair i (Finset.mem_filter.mp hi).1 j
    (Finset.mem_filter.mp hj).1 ne) x).resolve_left (not_not.mpr tx)
  apply a
  rw[map_add,map_mul,map_mul,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,
    zero_mul,zero_mul,zero_add]
 have count:roots.card≤t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have cut:(roots.biUnion bad).card≤t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by simpa using count)
 refine ⟨U \ roots.biUnion bad,Finset.sdiff_subset,?_,?_⟩
 ·have c:U.card≤(U \ roots.biUnion bad).card+(roots.biUnion bad).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i hi
 obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
 apply (zcop _ _).mpr
 intro x
 by_cases tx:zmap x t=0
 ·right
  intro hz
  exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
   Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
 ·exact Or.inl tx
theorem strong60 {ℓ:ℕ} {p q A B c T:K[X]} (D:KerD45Data)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:4*1477540+cost D≤(∑i∈fitsProjective47 D p (q*T) T,unitFee60 D i)+4*(ℓ+Tloss47 D T)+(312821+2*D.n3)):
  4*1477540+cost D≤(∑i∈fitsProjective47 D A B T,unitFee60 D i)+4*(ℓ+Tloss47 D T)+(312821+2*D.n3):=by
  have sub:fitsProjective47 D p (q*T) T⊆fitsProjective47 D A B T:=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
  exact le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset sub) _) _)
