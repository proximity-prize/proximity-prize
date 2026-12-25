import ProximityPrize.SubmissionBinaryLower.MuEnd60
import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbSix47

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open B6407NativeLabelAssembly
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
private theorem one_scale49 (i:K→+*F) (x:F) {U V:K[X]} (un:U≠0) (vn:V≠0)
  (low:v4 i x U≤ v4 i x V):
  ∃R:K[X],R≠0∧v4 i x R=0∧U^2∣V^2*R:=by
 obtain ⟨g,a,b,gn,cp,he,hf⟩:=Span47.split_pair (A:=U) (B:=V) (Or.inl un)
 have an:=right_ne_zero_of_mul (he ▸ un:g*a≠0)
 have bn:=right_ne_zero_of_mul (hf ▸ vn:g*b≠0)
 rw[he,hf,vmul i x gn an,vmul i x gn bn] at low
 have au:v4 i x a=0:=by
  by_contra h
  have:=vnn i x a
  have ar:=(vroot i x an).mp (by omega)
  have br:=(vroot i x bn).mp (by omega)
  obtain ⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=> (p.map i).eval x) e
  simp[ar,br] at c
 refine ⟨a^2,pow_ne_zero _ an,by rw[vpow i x an,au,mul_zero],b^2,?_⟩
 rw[he,hf]
 ring
theorem scale49 (i:K→+*F) (x:F) (L:Fin 6→ K[X])
  (ln:∀j,L j≠0) (le:∀j,v4 i x (L j)≤ v4 i x (L 0)):
  ∃R:K[X],R≠0∧v4 i x R=0∧∀j,L j^2∣L 0^2*R:=by
 choose r rn rv rd using fun j=> one_scale49 i x (ln j) (ln 0) (le j)
 let R:=∏j,r j
 have n:R≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
 have h: ∀u:Finset (Fin 6),v4 i x (∏j∈u,r j)=0:=by
  intro u
  induction u using Finset.induction_on with
  | empty=> simp only[Finset.prod_empty];exact vunit i x (by simp)
  | @insert a u ha ih=>
   have u0:(∏j∈u,r j)≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
   rw[Finset.prod_insert ha,vmul i x (rn a) u0,ih,rv,zero_add]
 refine ⟨R,n,h Finset.univ,fun j=> (rd j).trans (mul_dvd_mul_left _ ?_)⟩
 exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
theorem choose_six49 (U:Finset K) (card:U.card=2000) (cost val:K→ℤ) (nn:∀y,0≤ cost y):
  ∃w:Fin 6→ K,Function.Injective w∧(∀j,w j∈U)∧(∀j,val (w j)≤ val (w 0)) ∧
   1995*cost (w 0)≤∑y∈U,cost y:=by
 let total:=∑y∈U,cost y
 let A:=U.filter (fun y=>1995*cost y≤ total)
 have sub:A⊆U:=Finset.filter_subset _ _
 have bound:6≤ A.card:=by
  by_contra! h
  have sz:1995≤(U\A).card:=by rw[Finset.card_sdiff_of_subset sub];omega
  have zn:0≤ total:=Finset.sum_nonneg fun y _=>nn y
  have pos:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz) zn
  have add:=Finset.sum_le_sum (s:=U\A) (f:=fun _=>total+1) (g:=fun y=>1995*cost y) (by
   intro y hy
   obtain ⟨u,n⟩:=Finset.mem_sdiff.mp hy
   have ne: ¬1995*cost y≤ total:=fun g=>n (Finset.mem_filter.mpr ⟨u,g⟩)
   omega)
  have rest:(∑y∈U\A,cost y)≤ total:=Finset.sum_le_sum_of_subset_of_nonneg
   Finset.sdiff_subset (fun y _ _=>nn y)
  rw[←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_add,mul_one] at add
  norm_num at pos
  omega
 have sz:Fintype.card (Fin 6)≤ Fintype.card ↥A:=by simpa using bound
 obtain ⟨j⟩:=Function.Embedding.nonempty_of_card_le sz
 obtain ⟨k,_,maxv⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 6))
  (fun z=>val (j z).val) Finset.univ_nonempty
 let w (a:Fin 6):=(j (Equiv.swap 0 k a)).val
 have e:w 0=(j k).val:=by simp[w]
 refine ⟨w,Subtype.val_injective.comp (j.injective.comp (Equiv.swap (0:Fin 6) k).injective),
  fun a=>sub (j (Equiv.swap 0 k a)).prop,?_,?_⟩
 ·intro a;rw[e];exact maxv _ (Finset.mem_univ _)
 ·rw[e];exact (Finset.mem_filter.mp (j k).prop).2
end
section
private theorem one_scale60 (i:K→+*F) (x:F) {U V:K[X]} (un:U≠0) (vn:V≠0)
  (low:v4 i x U≤ v4 i x V):
  ∃R:K[X],R≠0∧v4 i x R=0∧U∣V*R:=by
 obtain ⟨g,a,b,gn,cp,he,hf⟩:=Span47.split_pair (A:=U) (B:=V) (Or.inl un)
 have an:=right_ne_zero_of_mul (he ▸ un:g*a≠0)
 have bn:=right_ne_zero_of_mul (hf ▸ vn:g*b≠0)
 rw[he,hf,vmul i x gn an,vmul i x gn bn] at low
 have au:v4 i x a=0:=by
  by_contra h
  have:=vnn i x a
  have ar:=(vroot i x an).mp (by omega)
  have br:=(vroot i x bn).mp (by omega)
  obtain ⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=> (p.map i).eval x) e
  simp[ar,br] at c
 refine ⟨a,an,au,b,?_⟩
 rw[he,hf]
 ring
theorem pierce (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
  (vy:y≠v) (vz:v≠z) (S0:K[X]) (ls:l.L v∣l.L y*S0) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
  (m n:K[X]) (o:Orth g p m n (g.t*l.triple60 hz)):
  g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)^2∣b.cross z y*S0*Q*n∧g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)^2∣b.cross z y*S0*Q*m:=by
 have c (w:K) (h:w∈l.V):g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)^2∣(n+C (w^q)*m)*b.cross z w*Q:=by
  have e:=o.carry (l.sub hz) (l.sub h) rfl
  rcases ok with rfl|rfl
  ·exact e.1
  ·exact e.2
 apply Mob47.two_points _ _ _ _ _ (Mob47.unit_diff hq vy)
 ·convert dvd_mul_of_dvd_right (c _ hy) S0 using 1
  ring
 ·apply (Mob47.unit_diff hq vz).dvd_mul_left.mp
  obtain ⟨e,eq⟩:=ls
  convert dvd_mul_of_dvd_right (c _ hv) ((C (y^q)-C (z^q))*e) using 1
  rw[l.cross_formula hz hy,l.cross_formula hz hv]
  linear_combination (C (v^q)-C (z^q))*(C (y^q)-C (z^q))*(n+C (v^q)*m)*l.L z*(l.a0*l.c1+l.a1*l.c0)*Q*eq
private theorem scaleMu51 (L u v a c:Fin 4→K[X]) (P:K[X]) (pc:∀j,P=L j*c j):
  (∏j,L j)*μ (fun _=>1) u v (fun j=>c j*a j)=
   P*μ L (fun j=>u j*L j) (fun j=>v j*L j) a:=by
 let A:=Matrix.of fun j:Fin 4=> ![c j*a j,1,u j,v j]
 let B:=Matrix.of fun j:Fin 4=> ![a j,L j,u j*L j,v j*L j]
 let C:Fin 4→K[X]:=![P,1,1,1]
 have prod : ∏j,C j=P:=by simp[C,Fin.prod_univ_succ]
 have e:(Matrix.of fun j k=>L j*A j k)=(Matrix.of fun j k=>C k*B j k):=by
  ext j k:1
  fin_cases k<;>simp[A,B,C,pc j]<;>ring
 have d:=congrArg Matrix.det e
 rw[Matrix.det_mul_column,Matrix.det_mul_row,prod] at d
 exact d
theorem orthScaled51 {z:K} (hz:z∈l.V) (w:Fin 4→K) (hw:∀j,w j∈l.V) (c:Fin 4→K[X])
  (P:K[X]) (pc:∀j,P=l.L (w j)^2*c j)
  (same:l.van65 w):
  let u:=fun j=>C ((w j)^q)^2
  let v:=fun j=>C ((w j)^q)^4
  let a:=fun j=>c j*b.m (w j)
  let m:=μ (fun _=>1) u v a
  let n:=μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)
  ∃m' n',m=l.triple60 hz*m' ∧ n=l.triple60 hz*n' ∧ Orth g p m' n' (g.t*l.triple60 hz):=by
 intro u v a
 let L:=fun j=>l.L (w j)^2
 let a':=fun j=>C ((w j)^q)*a j
 let m:=μ (fun _=>1) u v a
 let n:=μ (fun _=>1) u v a'
 have hh:g.t*l.triple60 hz^2∣m*g.h 0+n*g.h 1:=by
  refine μlin _ _ _ a a' (P*l.u0) (P*l.u1) (P*l.u2) _ _ _ _ g.tn ?_
  intro j
  rw[pc j]
  obtain ⟨D,ed⟩:=l.second _ (hw j)
  have dd:l.triple60 hz^2∣D:=by
   rw[l.trip60 hz (hw j)]
   unfold triple60
   apply at4_dvd47 i (pow_ne_zero 2 (loc_nonzero _))
   intro x dn
   have v:=l.second62 (hw j) D ed x dn
   have u:=(b.triple_score50 (l.sub (hw j)) x).2
   rw[vpow i x (loc_nonzero _)]
   have ns:=(b.triple_score50 (l.sub (hw j)) x).1
   have nn:=vnode i x
   have:=vnn i x D;omega
  have d:=dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (g.t^2)) dd) (c j)
  rw[←ed,sq,mul_assoc g.t g.t] at d
  convert d using 1
  unfold a' a u v
  ring
 have e:=l.orth_std w hw same
 have dm:(∏j,L j)*m=P*l.m0 w (l.X2 w):=
  scaleMu51 L u v (P0 (b:=b) w) c P pc
 have dn:(∏j,L j)*n=P*l.m1 w (l.X2 w):=by
  have ea:a'=(fun j=>c j*P1 (b:=b) w j):=by
   ext j:1
   unfold a' a P1
   ring
  unfold n
  rw[ea]
  exact scaleMu51 L u v (P1 (b:=b) w) c P pc
 have ne:(∏j,L j)≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (l.ln (hw j))
 have tn:l.triple60 hz≠0:=loc_nonzero _
 have div (r:Fin 4→K[X]) (hr:∀j,l.triple60 hz∣r j):l.triple60 hz∣μ (fun _=>1) u v r:=by
  apply at4_dvd47 i tn
  intro x nz
  have a0:=muAt60 (i:=i) x (fun _=>1) u v r (fun _=>0) (v4 i x (l.triple60 hz))
    (fun _=>a40 i x _) (fun _=>a40 i x _) (fun _=>a40 i x _)
    (fun j h=>by rw[zero_add];exact vdvd i x h (hr j)) nz
  simpa using a0
 have da (j:Fin 4):l.triple60 hz∣a j:=by
  apply dvd_mul_of_dvd_right
  rw[l.trip60 hz (hw j)]
  unfold triple60
  apply at4_dvd47 i (loc_nonzero _)
  intro x _
  have fv:=(b.row _ (l.sub (hw j))).vmb i x
  rw[←b.me (l.sub (hw j))] at fv
  have:=vnn i x (f.b (w j))
  have:=vnn i x r.l
  have:=vnn i x (b.m (w j))
  have u:=(b.triple_score50 (l.sub (hw j)) x).2
  omega
 obtain ⟨M,me⟩:=div a da
 obtain ⟨N,ne'⟩:=div a' (fun j=>dvd_mul_of_dvd_right (da j) _)
 change m=_ at me
 change n=_ at ne'
 refine ⟨M,N,me,ne',?_,?_,?_⟩
 ·rw[me,ne',mul_assoc,mul_assoc (l.triple60 hz) N,←mul_add,
    show g.t*l.triple60 hz^2=l.triple60 hz*(g.t*l.triple60 hz) by ring] at hh
  exact (mul_dvd_mul_iff_left tn).mp hh
 all_goals
  apply mul_left_cancel₀ tn
  rw[mul_zero,mul_add,←mul_assoc,←mul_assoc _ N,←me,←ne']
 ·apply mul_left_cancel₀ ne
  rw[mul_zero,mul_add,←mul_assoc,←mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,←mul_add,e.bb,mul_zero]
 ·apply mul_left_cancel₀ ne
  rw[mul_zero,mul_add,←mul_assoc,←mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,←mul_add,e.ff,mul_zero]
theorem six (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
  (vy:y≠v) (vz:v≠z) (S0:K[X]) (ls:l.L v∣l.L y*S0) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
  (w:Fin 6→ K) (hw:∀j,w j∈l.V) (inj:Function.Injective w)
  (same:∀k:Fin 4→Fin 6,l.van65 (fun j=>w (k j)))
  (R:K[X]) (rv: ∀j,l.L (w j)^2∣l.L (w 0)^2*R):
  g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)^3∣b.cross z y*S0*b.m (w 0)*R*Q:=by
 let G:=b.cross z y*S0*Q
 choose c hc using rv
 have h0:c 0=R:=mul_left_cancel₀ (pow_ne_zero _ (l.ln (hw 0))) (hc 0).symm
 have e (k:Fin 4→Fin 6):
   let a:=fun j=>c (k j)*b.m (w (k j))
   let u:=fun j=>C ((w (k j))^q)^2
   let v:=fun j=>C ((w (k j))^q)^4
   g.t*l.triple60 hz^3∣G*μ (fun _=>1) u v (fun j=>C ((w (k j))^q)*a j) ∧
   g.t*l.triple60 hz^3∣G*μ (fun _=>1) u v a:=by
  intro a u v
  obtain ⟨m,n,em,en,o⟩:=l.orthScaled51 hz (fun j=>w (k j)) (fun j=>hw _) (fun j=>c (k j)) _ (fun j=>hc (k j)) (same k)
  obtain ⟨d1,d2⟩:=l.pierce hq hz hy hv vy vz S0 ls Q ok _ _ o
  rw[en,em,pow_succ,mul_comm (l.triple60 hz) n,mul_comm (l.triple60 hz) m,←mul_assoc,←mul_assoc G,←mul_assoc G]
  exact ⟨mul_dvd_mul d1 (dvd_refl _),mul_dvd_mul d2 (dvd_refl _)⟩
 have s:=ab_six47 hq w inj (fun j=>c j*b.m (w j)) (fun _=>1) (g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)^3) G 1 (by simp)
  (fun _=>one_ne_zero)
  (fun k=>by simpa only [one_pow,mul_one,μ,triple60] using (e k).2)
  (fun k=>by simpa only [one_pow,mul_one,μ,triple60] using (e k).1)
 simp only[Six47.mass,one_pow,Finset.prod_const_one,mul_one,h0] at s
 convert s using 1
 unfold G
 ring
def e49 (y:K):=if hy:y∈l.V then (b.row y (l.sub hy)).E else 0
def flux60 (x:F) (z w:K):ℤ:=4*v4 i x (b.cross z w)+2*v4 i x (l.e49 w)
theorem flux_nn (x:F) (z w:K):0≤l.flux60 x z w:=by
 have:=vnn i x (b.cross z w)
 have:=vnn i x (l.e49 w)
 unfold flux60
 omega
theorem cheap49 (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=2000) (sub:U⊆l.V.erase z)
 (same:l.good65 U) (x:F) (ht:0< v4 i x b.T):
 ∃A:K[X],A≠0∧g.t*l.triple60 hz^3∣A*p.FF z∧g.t*l.triple60 hz^3∣A*p.dd g z∧l.triple60 hz^3∣A ∧
   4*v4 i x (l.triple60 hz)≤v4 i x A ∧
   1995*(4*v4 i x A+4*v4 i x (l.triple60 hz))≤1995*(2*v4 i x b.B+2*v4 i x r.l)
    +∑w∈U,l.flux60 x z w:=by
 obtain ⟨w,inj,su,lim,pay⟩:=choose_six49 U card (l.flux60 x z) (fun y=>v4 i x (l.L y)) (l.flux_nn x z)
 have hw (j:Fin 6):w j∈l.V:=Finset.mem_of_mem_erase (sub (su j))
 have wz (j:Fin 6):w j≠z:=(Finset.mem_erase.mp (sub (su j))).1
 let L:=fun j=>l.L (w j)
 have n (j:Fin 6):L j≠0:=l.ln (hw j)
 obtain ⟨R,rn,rv,rd⟩:=scale49 i x L n lim
 obtain ⟨u,un,uv,ud⟩:=one_scale60 i x (n 1) (n 0) (lim 1)
 have m0:=b.mn (l.sub (hw 0))
 have dn:=l.cross_ne hq ok hz (hw 0) (wz 0)
 have a0:=mul_ne_zero (mul_ne_zero dn un) m0
 have ph:=l.six hq hz (hw 0) (hw 1) (inj.ne (by decide)) (wz 1) u ud
 have co (k:Fin 4→Fin 6):=same (fun j=>w (k j)) (fun j=>su _)
 refine ⟨_,mul_ne_zero a0 rn,ph _ (Or.inl rfl) w hw inj co R rd,
   ph _ (Or.inr rfl) w hw inj co R rd,?_,?_,?_⟩
 ·have a:=b.common54 (l.sub hz) (l.sub hz)
  have c:=b.common54 (l.sub hz) (l.sub (hw 0))
  have t:l.triple60 hz^2∣b.cross z (w 0):=by
   rw[sq]
   exact dvd_sub (mul_dvd_mul a.1 c.2) (mul_dvd_mul c.1 a.2)
  have d:l.triple60 hz∣b.m (w 0):=by
   rw[l.trip60 hz (hw 0)]
   apply at4_dvd47 i (loc_nonzero _)
   intro x _
   have e:=(b.row _ (l.sub (hw 0))).vmb i x
   rw[←b.me (l.sub (hw 0))] at e
   have:=vnn i x (f.b (w 0))
   have:=vnn i x r.l
   have:=vnn i x (b.m (w 0))
   have v:=(b.triple_score50 (l.sub (hw 0)) x).2
   omega
  rw[pow_succ]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left t _) d) _
 ·rw[vmul i x a0 rn,vmul i x (mul_ne_zero dn un) m0]
  have p:=vnn i x (b.cross z (w 0)*u)
  have br:=l.cross_ne hq ok hz (hw 0) (wz 0)
  have bc:=(b.common54 (l.sub hz) (l.sub hz))
  have by0:=(b.common54 (l.sub hz) (l.sub (hw 0)))
  have cc:=vdvd i x br (show l.triple60 hz^2∣b.cross z (w 0) by rw[sq];exact dvd_sub (mul_dvd_mul bc.1 by0.2) (mul_dvd_mul by0.1 bc.2))
  unfold triple60 at cc
  rw[vpow i x (loc_nonzero _)] at cc
  rw[vmul i x dn un]
  have:=vnn i x u
  have q:=vnn i x R
  have v:=vnn i x (b.m (w 0))
  have bc0:=vnn i x (b.cross z (w 0))
  by_cases tr:0<v4 i x (l.triple60 hz)
  ·have a:=(Twin.vtriple49 i x tr).2
   have e:=(b.triple_row53 (l.sub hz) (l.sub (hw 0)) x tr).1
   have h:=b.triple_b52 (l.sub (hw 0)) x ht (by
    change 0<v4 i x (l.triple60 (hw 0));rw[l.trip60 (hw 0) hz];exact tr)
   have d:=(b.row _ (l.sub (hw 0))).vmb i x
   rw[←b.me (l.sub (hw 0))] at d
   have ll:=vnn i x r.l
   unfold triple60 at *;omega
  omega
 rw[vmul i x a0 rn,vmul i x (mul_ne_zero dn un) m0,vmul i x dn un,rv,uv]
 have c1:=b.extra60 (w 0) (l.sub (hw 0)) x ht
 change _+2*v4 i x (l.triple60 (hw 0))≤_ at c1
 rw[l.trip60 (hw 0) hz] at c1
 have m:=(b.row _ (l.sub (hw 0))).vmb i x
 rw[←b.me (l.sub (hw 0))] at m
 rw[flux60,e49,dite_eq_left (hw 0)] at pay
 omega
