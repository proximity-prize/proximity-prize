import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
set_option linter.all false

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
section
set_option maxHeartbeats 4200000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
/-- At a triple site, either both core coefficients vanish or the site
uses up a root of the residual factor of a or of the linear factor of b. -/
private theorem markCount67 {D:KerD45Data} (s:KerD45Syzygy D)
    {H u g e r p:K[X]} (en:e≠0) (gn:g≠0) (pn:p≠0) (rn:r≠0)
    (hl:H*u=Ndom) (hh:H=loc (nativeHighSites D))
    (ha:D.gj 2=e*p) (hb:∃ b:K[X],b∣p∧D.gj 1=H*(b*g)*r)
    (bn:D.gj 1≠0):
    ∃ A:Finset L₀,Rank3.Marked67 ι₀ H g e A∧D.n3≤A.card+p.natDegree+r.natDegree:=by
 let F:=loc (Frame.triple49 D)
 let T:=(F.map ι₀).roots.toFinset
 let A:=T.filter (fun x=>0<v4 ι₀ x H∧0<v4 ι₀ x g∧0<v4 ι₀ x e)
 refine ⟨A,fun x h=>(Finset.mem_filter.mp h).2,?_⟩
 have ad:A⊆T:=Finset.filter_subset _ _
 have hn:H≠0:=left_ne_zero_of_mul (show H*u≠0 by rw[hl];exact ndomN)
 have hd:F∣H:=by
  rw[hh]
  apply Finset.prod_dvd_prod_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2≤3) (Finset.mem_filter.mp hj).2⟩
 have point (x:L₀) (hx:x∈T):
    v4 ι₀ x F≤(if x∈A then (1:ℤ) else 0)+v4 ι₀ x p+v4 ι₀ x r:=by
  have pv:=vnn ι₀ x p
  have rv:=vnn ι₀ x r
  by_cases hit:0<v4 ι₀ x F
  case neg => split <;> omega
  have tv:=Frame.vtriple49 ι₀ x hit
  change v4 ι₀ x Ndom=1∧v4 ι₀ x F=1 at tv
  have hpos:=hit.trans_le (vdvd ι₀ x hn hd)
  by_cases good:x∈A
  ·rw[if_pos good];omega
  rw[if_neg good]
  by_contra! bad
  obtain ⟨j,hj,hj'⟩:=vloc (A:=Frame.triple49 D) ι₀ x hit
  obtain ⟨_,_,b,a⟩:=Frame.shiftCore52 (S:=s) ι₀ x bn j hj' (Finset.mem_filter.mp hj).2
  rw[ha,vmul ι₀ x en pn] at a
  have hlim:=vdvd ι₀ x ndomN (show H∣Ndom by rw[←hl];exact dvd_mul_right _ _)
  have gpos:0<v4 ι₀ x g:=by
   obtain ⟨v,vd,eq⟩:=hb
   have vn:=ne_zero_of_dvd_ne_zero pn vd
   have hv:=vdvd ι₀ x pn vd
   rw[eq,vmul ι₀ x (mul_ne_zero hn (mul_ne_zero vn gn)) rn,vmul ι₀ x hn (mul_ne_zero vn gn),vmul ι₀ x vn gn] at b
   omega
  exact good (Finset.mem_filter.mpr ⟨hx,hpos,gpos,by omega⟩)
 have bound:=Finset.sum_le_sum (s:=T) point
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Rank3.count67 A T ad,vFull ι₀ F T Finset.Subset.rfl] at bound
 have pd:=vSum ι₀ p T
 have rd:=vSum ι₀ r T
 have fd:F.natDegree=D.n3:=Frame.triple_degree49
 omega

theorem band_values47 (k den mid e g p d c l h r x w a t paid:ℕ)
  (pick:(4*k+l≤1048577+den∨5*k≤1054700+2*den)∧4*k+l≤1050600+den∧k+l≤364628)
  (dues:2197*e+2507*l≤312578000+1197*(paid+d+k))
  (hl:h+l=2097152) (ad:e+p+l≤ k) (bd:g+d≤ k) (cd:c+l≤4194300+k)
  (ps:den+p+l≤ k) (wide:den+e+p+l≤ k+t) (wide2:den+g+d≤ k+t)
  (ub:t≤ e) (md:mid+e+p+l≤ k+g+d) (rd:r+h+d≤ c+p∨r=0)
  (xd:x≤2*p+d) (aa:a+h≤ max (2*g+2*p+c) (e+p+2*r)∨a=0)
  (ww:w+3*h+3*p≤ max (max (6*g+2*x+c) (e+p+2*a)) (h+4*g+d+x+a)):
  2*e+l+2*x+w+max (2*g+x+c) (h+d+a)<3*h+3*p+paid∧e+l+w<2*t+paid:=by
 rcases pick with ⟨pick|pick,cap,sz⟩ <;> lia
end
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
private theorem compression (κ p E W₀ R:K[X])
  (pn:p≠0) (dp:p.derivative=0)
  (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (eq:p*(Ndom^3*(p^2*E)+W₀^4)=R)
  (nz:L κ E≠0):
  3*2097152+3*p.natDegree+(L κ E).natDegree≤ R.natDegree:=by
 let V:=Ndom^3*(p^2*E)+W₀^4
 have sm:L κ (p^2*E)=p^2*L κ E:=by
  unfold L
  rw[hasse2_mul,hasse2_square,dp,derivative_mul,derivative_square]
  ring
 have ident:Ndom^4*(p^2*L κ E)=Ndom*L κ V+Ndom.derivative*V.derivative:=by
  rw[←sm,←Span47.cubic_delta κ Ndom _ mh]
  unfold L V
  rw[map_add,hasse2_fourth,derivative_add,derivative_fourth,add_zero,add_zero]
 have vn:V≠0:=by
  intro e
  have lhs:=mul_ne_zero (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz)
  apply lhs
  rw[ident,e]
  simp[L]
 have vl:(L κ V).natDegree≤ V.natDegree:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (Polynomial.natDegree_hasseDeriv_le V 2).trans (Nat.sub_le _ _)
  ·have h:=natDegree_mul_le (p:=κ) (q:=V.derivative)
   have:=natDegree_derivative_le V
   omega
 have a:=(natDegree_add_le (Ndom*L κ V) (Ndom.derivative*V.derivative)).trans
  (max_le_max (natDegree_mul_le.trans (Nat.add_le_add (Nat.le_refl _) vl))
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le Ndom)
    (natDegree_derivative_le V))))
 rw[←ident,natDegree_mul (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz),
  natDegree_mul (pow_ne_zero 2 pn) nz,natDegree_pow,natDegree_pow,locator_degree] at a
 change p*V=R at eq
 rw[←eq,natDegree_mul pn vn]
 omega
theorem compressed50 {w:K[X]} (fl: ∀ i,(a.p i).derivative=0)
  (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X]) (hl:f.H*u=Ndom)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (c:ℕ) (cc: ∀i j,(a.M i j).natDegree≤ c)
  (nz:L κ ((a.g*a.χ)^2*a.e^3*u*w)≠0):
  3*2097152+3*ht a.p+(L κ ((a.g*a.χ)^2*a.e^3*u*w)).natDegree ≤
  6*a.g.natDegree+3*a.e.natDegree+4*u.natDegree+3*a.χ.natDegree+
   max (2*a.g.natDegree+a.χ.natDegree+c) (f.H.natDegree+ht a.d+ht b.A):=by
 obtain ⟨i,ni,hi⟩:=a.pp.live
 obtain ⟨n,dn⟩:=s i
 have eq:a.p i*(Ndom^3*((a.p i)^2*((a.g*a.χ)^2*a.e^3*u*w))+(a.e*u*n)^4)=
   a.g^6*a.e^3*u^4*a.χ^3*(a.g^2*a.χ*a.M i i+f.H*a.d i*b.A i):=by
  have t:=e i i
  unfold err Δ at t
  rw[←hl,show (a.e*u*n)^4=(a.e*u)^4*(n^2)^2 by ring,←dn]
  linear_combination -(a.g*a.χ)^2*a.e^3*u^4*t+
   a.p i*(a.e*u)^4*(a.g*a.χ*b.A i)^2*CharTwo.two_eq_zero (R:=K[X])
 rw[←hi]
 apply (compression _ _ _ _ _ ni (fl i) kd mh eq nz).trans
 apply natDegree_mul_le.trans
 apply Nat.add_le_add
 ·have h:=natDegree_mul_le (p:=a.g^6*a.e^3*u^4) (q:=a.χ^3)
  have h':=natDegree_mul_le (p:=a.g^6*a.e^3) (q:=u^4)
  have h'':=natDegree_mul_le (p:=a.g^6) (q:=a.e^3)
  simp only[natDegree_pow] at h h' h''
  omega
 ·apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add _ (cc i i)
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
  ·exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add_left (at_le _ _) _)) (at_le _ _))
end Project
end Duo47
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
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
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
variable {k den mid:ℕ} (p:f.Bands k den mid)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem dues67 (hard:f.Hard) (bn:∀z∈S,f.b z≠0) (hs:100000000≤S.card):
   ∃ A:Finset L₀,Rank3.Marked67 ι₀ f.H a.g a.e A ∧
    2197*a.e.natDegree+2507*p.r.l.natDegree≤312578000+1197*(A.card+ht a.d+k):=by
 obtain ⟨_,_,_,costs⟩:=hard
 have card:=a.t.card
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<a.t.I₀.card by omega)
 have mem:=a.t.sub hz
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 obtain ⟨_,D,s,fa,fb,_,hh,cap,_⟩:=costs z mem
 have az:=f.an z mem
 have bz:=bn z mem
 rw[ha] at az
 rw[hb] at bz
 have pn:=right_ne_zero_of_mul az
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
 have rn:=right_ne_zero_of_mul bz
 have dx:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,zc47_deg])
 let P:=h*atx a.p (zc47 q z)
 have pN:P≠0:=mul_ne_zero hn pn
 have ae:f.a z=a.e*P:=by rw[ha];unfold P;ring
 have be:D.gj 1≠0:=by rw[←fb,hb];exact mul_ne_zero f.hn bz
 obtain ⟨A,good,pay⟩:=markCount67 s a.en a.gn pN rn p.r.hl hh (fa.symm.trans ae)
    ⟨h,dvd_mul_right _ _,by rw[←fb,hb,mul_assoc f.H]⟩ be
 refine ⟨A,good,?_⟩
 have low:=congrArg natDegree hh
 rw[loc_deg,nativeHighSites_card] at low
 have size:=D.n_sum_eq_N
 norm_num[N] at size
 have hn0:=congrArg natDegree p.r.hl
 have ln:=right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn ln,locator_degree] at hn0
 have price:=cap.2.2.2.1
 have deg:=p.ad z mem
 have cost:=(degABC D).1
 rw[←fa,ae,natDegree_mul a.en pN] at cost
 rw[ae,natDegree_mul a.en pN] at deg
 omega

theorem price_end (hq:q=1∨q=2) (hs:100000000≤ S.card)
  (bn: ∀z∈S,f.b z≠0) (pick:(4*k+p.r.l.natDegree≤1048577+den∨5*k≤1054700+2*den)∧
    4*k+p.r.l.natDegree≤1050600+den∧k+p.r.l.natDegree≤364628)
  (paid:ℕ) (dues:2197*a.e.natDegree+2507*p.r.l.natDegree≤312578000+1197*(paid+ht a.d+k))
  (flat: ∀ i,(a.p i).derivative=0)
  {w:K[X]} (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn:w≠0)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative):
  (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)≠0 →
   (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)).natDegree+w.natDegree <
    6*a.g.natDegree+a.e.natDegree+a.χ.natDegree+paid) ∧
  a.e.natDegree+p.r.l.natDegree+w.natDegree<2*(denominator a.e).natDegree+paid:=by
 have hc:=a.c_price p hq hs
 obtain ⟨ad,ps,wide,md⟩:=a.pp_cost p flat hq hs
 obtain ⟨bd,wide2⟩:=a.dd_cost p flat hq hs bn
 have hl:=congrArg natDegree p.r.hl
 have l0:p.r.l≠0:=right_ne_zero_of_mul
  (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn l0,locator_degree] at hl
 have ht:=p.r.ld
 have low:=p.ld
 obtain ⟨eq,le⟩:=band_values47 k den mid _ _ _ _ _ _ _ _ _ _ _ _ paid pick dues hl
  ad bd (by omega) ps wide wide2 a.den_le md (costL (l:=l) hc) a.χd
  (b.costA hc) (b.costW hc e wn)
 refine ⟨?_,le⟩
 intro nz
 have:=b.compressed50 flat e s p.r.l p.r.hl κ kd mh _ hc nz
 omega
end Project
variable {k den mid:ℕ} (p:f.Bands k den mid)
include a p in
theorem impossible (hq:q=1∨q=2) (hs:100000000≤ S.card) (wide:f.Wider)
  (bn: ∀z∈S,f.b z≠0) (hard:f.Hard) (pick:(4*k+p.r.l.natDegree≤1048577+den∨5*k≤1054700+2*den)∧
    4*k+p.r.l.natDegree≤1050600+den∧k+p.r.l.natDegree≤364628):False:=by
 obtain ⟨l⟩:=a.link
 by_cases flat:(a.p false*a.p true).derivative=0
 ·have fl:=a.flat_of flat
  obtain ⟨b⟩:=l.project
  obtain ⟨w,e⟩:=b.weave
  have small:=a.psmall fl wide hq hs p.ad p.wd pick.2.1
  obtain ⟨bound,denom,_,_⟩:=a.pp_cost p fl hq hs
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),locator_degree] at h
  have joint:a.e.natDegree+5*ht a.p+5237777≤3*f.H.natDegree:=by
   clear * - small bound denom pick h
   omega
  have s:=b.sqA small joint
  have wn:=b.nonzero hs e s
  obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
  obtain ⟨A,marks,dues⟩:=Project.dues67 (a:=a) p hard bn hs
  obtain ⟨cap,wd⟩:=b.price_end p hq hs bn pick A.card dues fl e wn s κ kd mh
  obtain ⟨y,dv⟩:=b.fourth_div fl e s p.r.l p.r.hl
  exact rank3_value47 f.H p.r.l a.g a.e w a.χ y κ marks p.r.hl a.gn a.en wn a.χn
    kd mh cap wd dv (b.sharedC e wn) (b.shared e wn) (b.odd e s wn)
 ·obtain ⟨b⟩:=l.tangent flat
  apply b.impossible hq hs hard bn
  have:=a.t.card
  obtain ⟨z,hz,hh⟩:=ht_point a.d hq (by omega:4≤a.t.I₀.card) true
  change ht a.d≤(atx a.d ((zc47 q z)^2)).natDegree at hh
  obtain ⟨m,_,he,_⟩:=a.factored z hz
  have n:=bn z (a.t.sub hz)
  have d:=p.bd z (a.t.sub hz)
  have an:=f.an z (a.t.sub hz)
  have ad:=p.ad z (a.t.sub hz)
  have wd:=p.wd z (a.t.sub hz)
  have adeg:(denominator (f.a z)).natDegree≤(f.a z).natDegree:=by
   simpa using (denom_add an (one_ne_zero:(1:K[X])≠0)
    (one_ne_zero:(1:K[X])≠0) derivative_one).1
  rw[he] at n d
  have hn:=left_ne_zero_of_mul n
  rw[natDegree_mul hn (right_ne_zero_of_mul n),natDegree_mul (left_ne_zero_of_mul hn) a.gn] at d
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),locator_degree] at h
  omega
end Duo47
end Family47
end
section
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
private theorem nontrivial {R T U V:K[X]} (hq:q=1∨q=2) (hs:4≤ S.card)
  (nz:U≠0∨V≠0∨R≠0∨T≠0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  R≠0∨T≠0:=by
 by_contra! h
 have j (z:K) (hz:z∈S):
   0∣cubic47 (zc47 q z) U 0 V 0:=by
  have e:=rel z hz
  rw[ax47,h.1,h.2,mul_zero,add_zero,mul_zero] at e
  simpa [cubic47,bx47] using (mul_eq_zero.mp e).resolve_left (f.an z hz)
 obtain ⟨a,_,b,_⟩:=cubic47_dvd hq hs j
 simp at a b
 simp[a,b,h.1,h.2] at nz
private theorem lin_slope {R T U V:K[X]} (hq:q=1∨q=2) (hs:4≤ S.card)
  (nz:U≠0∨V≠0∨R≠0∨T≠0) (e:rs47 R T U 0 V=0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  ∃A B D:K[X],D≠0∧∀z∈S,ax47 (zc47 q z) R T≠0 →
    f.a z*(A+zc47 q z*B)=f.b z*D:=by
 have hn:=f.nontrivial hq hs nz rel
 unfold rs47 at e
 rw[mul_zero,sub_zero] at e
 by_cases n:T=0
 ·have nr:=hn.resolve_right (not_not.mpr n)
  have v:V=0:=by
   rw[n,zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
   exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nr)
  exact ⟨U,0,R,nr,fun z hz _=> by simpa [v,n,bx47,ax47] using rel z hz⟩
 refine ⟨R*V,T*V,T^2,pow_ne_zero _ n,?_⟩
 intro z hz h
 have t:=rel z hz
 apply mul_left_cancel₀ h
 have d:R^2*V=T^2*U:=by
  linear_combination e-T^2*U*CharTwo.two_eq_zero (R:=K[X])
 unfold ax47 bx47 at *
 linear_combination T^2*t+f.a z*d+f.a z*R*zc47 q z*T*V*CharTwo.two_eq_zero (R:=K[X])
private theorem ax_lost {R T:K[X]} (hq:q=1∨q=2) (n:R≠0∨T≠0):
  (S.filter fun z=> ax47 (zc47 q z) R T=0).card≤1:=by
 apply Finset.card_le_one.mpr
 intro x hx y hy
 by_contra ne
 have d:(zc47 q x-zc47 q y)*T=0:=by
  have e:=(Finset.mem_filter.mp hx).2
  have h:=(Finset.mem_filter.mp hy).2
  unfold ax47 at e h
  linear_combination e-h
 have tz:=(mul_eq_zero.mp d).resolve_left (zc47_unit hq ne).ne_zero
 have r:=(Finset.mem_filter.mp hx).2
 rw[ax47,tz,mul_zero,add_zero] at r
 simp[tz,r] at n
theorem to_linear (hq:q=1∨q=2) (hs:100000001≤ S.card) (dep:f.Dependent):
  Nonempty (f.Duo47)∨∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Linear:=by
 obtain ⟨U,V,R,T,nz,rel⟩:=dep
 have r (z:K) (hz:z∈S):
   f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T:=by
  unfold bx47 ax47 zc47
  rw[mul_zero,add_zero,← pow_mul]
  exact rel z hz
 have n:=f.nontrivial hq (by omega) nz r
 by_cases e:rs47 R T U 0 V=0
 ·right
  obtain ⟨u,v,d,dn,s⟩:=f.lin_slope hq (by omega) nz e r
  let J:=S.filter fun z=> ¬ax47 (zc47 q z) R T=0
  have sub:J⊆S:=Finset.filter_subset _ _
  have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> ax47 (zc47 q z) R T=0)
  have small:=ax_lost (S:=S) hq n
  refine ⟨J,sub,?_,u,v,d,dn,?_⟩
  ·unfold J;omega
  intro z hz
  exact s z (sub hz) (Finset.mem_filter.mp hz).2
 left
 have ac (z:K) (hz:z∈S):ax47 (zc47 q z) R T≠0:=by
  intro eq
  have h:=r z hz
  rw[eq,mul_zero] at h
  have t:=(mul_eq_zero.mp h).resolve_left (f.an z hz)
  exact e (by rw[rs47_ideal (zc47 q z),t,eq,mul_zero,zero_mul,add_zero])
 have pair:Pair47 f False R T U 0 V:=⟨ac,r,False.elim,fun _=>⟨rfl,e⟩⟩
 obtain ⟨t⟩:=pair.pack hq (by omega)
 exact t.duo hq (by omega)
end Family47
end
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
section
theorem sq_inj47 {a b:K[X]} (h:a^2=b^2):a=b:=by
 have z:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h,CharTwo.add_self_eq_zero]
 exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)
structure Cool (f:Twin S) where
 α:K[X]
 β:K[X]
 c:K[X]
 n:K[X]
 an:α≠0
 bn:β≠0
 cn:c≠0
 nn:n≠0
 hh:f.H=α^2
 jj:f.J=β^2
 cc:f.C0=c^2
 m2:n^2=f.m*f.E
 qh:f.Q*f.E=n*α^2
 gj:f.g*f.E=n*β^2
theorem cool (flat:f.C0.derivative=0):Nonempty (Cool f):=by
 obtain ⟨α,ha⟩:=(derivative_eq_zero_iff_sq _).mp f.Hflat
 obtain ⟨β,hb⟩:=(derivative_eq_zero_iff_sq _).mp f.jd
 obtain ⟨c,hc⟩:=(derivative_eq_zero_iff_sq _).mp flat
 obtain ⟨n,hn⟩:=(derivative_eq_zero_iff_sq _).mp (f.mflat flat)
 have a:α≠0:=by intro z;apply f.Hn;rw[ha,z,zero_pow (by decide:2≠0)]
 have b:β≠0:=by intro z;apply f.Jn;rw[hb,z,zero_pow (by decide:2≠0)]
 have d:c≠0:=by intro z;apply f.cn;rw[hc,z,zero_pow (by decide:2≠0)]
 have n0:n≠0:=by intro z;apply mul_ne_zero f.m0 f.en;rw[hn,z,zero_pow (by decide:2≠0)]
 refine ⟨⟨α,β,c,n,a,b,d,n0,ha,hb,hc,hn.symm,?_,?_⟩⟩
 ·rw[←ha]
  apply sq_inj47
  rw[mul_pow,mul_pow,←hn]
  linear_combination -f.E*f.mH flat
 ·rw[←hb]
  apply sq_inj47
  rw[mul_pow,mul_pow,←hn]
  linear_combination -f.E*f.mJ flat
namespace Cool
variable {f:Twin S} (p:Cool f)
include p
end Cool
end
end Twin
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)
section
structure Link (p:Cool f) where
 w:K[X]
 r:K[X]
 wn:w≠0
 ws:w^2=p.n*f.E*f.Y
 wa:p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
 rs:f.r*loc (low D)*f.E=p.n*r^2
 mw:Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r)
namespace Link
variable {p:Cool f} (v:Link p)
noncomputable def G:=p.n*loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*v.w
end Link
end
end Twin.Cool
namespace Twin.Cool.Link
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} (v:Link p)
section
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
structure Bridge (v:Link p) where
 W:K[X]
 H:K[X]
 U:K[X]
 HH:H^2=(D.gj 2*(p.n*loc (low D))).derivative
 UU:U^2=(loc (off S)*W).derivative
 gw:v.G*v.w=delta S*(W+p.n*loc (low D)*f.E^2*loc (low D)*loc (off S)^2*f.Δ*p.c)
namespace Bridge
variable {v:Link p} (b:Bridge v)
end Bridge
end
end Twin.Cool.Link
section
theorem at4_dvd47 {F:Type*} [Field F] [IsAlgClosed F] (i:K →+* F)
  {A B:K[X]} (an:A≠0) (v: ∀ x:F,At4 i x B (v4 i x A)):A∣B:=by
 by_cases z:B=0
 ·rw[z];exact dvd_zero _
 apply (Polynomial.map_dvd_map' i).mp
 apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i an) (mapN i z)).mpr
 rw[Multiset.le_iff_count]
 intro y
 rw[count_roots,count_roots]
 have h:=v y z
 unfold v4 mult at h
 omega
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)
noncomputable def Uden:=
  C f.γ*D.gj 2*f.E*loc (low D)*loc (off S)*f.Δ*f.Z0+
  p.n*p.β^2*loc (low D)*loc (off S)^2*delta S*f.Δ*f.B
end Twin.Cool
end
namespace Twin.Cool.Link
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} (v:Link p)
namespace Bridge
variable {v:Link p} (b:Bridge v)
noncomputable def Fdual (θ:K[X]):=
  θ*f.E*b.H*v.w+p.n*p.β*delta S*b.U
end Bridge
end Twin.Cool.Link
namespace Twin
theorem core47_flat {F:Type*} [Field F] [CharP F 2] (a:F[X]):
  (core47 a).derivative=0:=by
 let g:=core47 a
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have gd:g∣a.derivative:=EuclideanDomain.gcd_dvd_right a a.derivative
 have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
 simp only[derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
 have dg:g∣g.derivative:=by
  change g∣(EuclideanDomain.gcd a a.derivative).derivative
  rw[eg]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
   (dvd_mul_of_dvd_left gd _)
 by_cases h:g.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra nz
 exact ((Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz))
theorem core47_nonzero {F:Type*} [Field F] {a:F[X]} (an:a≠0):core47 a≠0:=by
 have d:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 intro h;rw[h] at d;exact an (zero_dvd_iff.mp d)
theorem core47_square {F:Type*} [Field F] [CharP F 2] {a b c g:F[X]}
  (gs:g^2=core47 a) (dv:c^2∣a*b^2):c∣g*b:=by
 obtain ⟨r,h⟩:=dv
 have e:=congrArg derivative h
 rw[derivative_mul,derivative_square,mul_zero,add_zero,derivative_mul,
  derivative_square,zero_mul,zero_add] at e
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,gs,core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,
   mul_right_comm a _ (b^2),mul_right_comm a.derivative _ (b^2),h,e]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
   (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
namespace Cool.Link.Bridge
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p} (b:Bridge v)
end Cool.Link.Bridge
end Twin
namespace Twin.Cool.Link.Bridge
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (b:Bridge v)
structure Fuse (b:Bridge v) where
 θ:K
 g:K[X]
 h:K[X]
 D0:K[X]
 ht:(C θ)^2=C f.γ
 gs:g^2=core47 (D.gj 2)
 gn:g≠0
 lh:g*b.Fdual (C θ)=p.n*f.E*p.α*h
 norm:p.Uden=p.n*p.α^2*D0
namespace Fuse
variable {b:Bridge v} (z:Fuse b)
end Fuse
end Twin.Cool.Link.Bridge
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)
theorem a4:p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4:=by
 have h:=f.Hsq
 rw[p.hh,p.jj,←pow_mul,←pow_mul] at h
 norm_num at h
 linear_combination -h-Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])
theorem meb:Ndom*f.E*D.gj 1*loc (low D)^2=(Ndom*p.n)^2:=by
 rw[mul_pow,p.m2]
 linear_combination Ndom*f.E*f.mm
namespace Link
variable {p:Cool f} (v:Link p)
structure Root (v:Link p) where
 ρ:K[X]
 V:K[X]
 vn:V≠0
 pf:ph S=loc (highPlaneSites S)^3*ρ
 vw:v.w=p.n*V
 dv:(f.E*loc (low D)*loc (off S)*ρ).derivative=V^4
end Link
end Twin.Cool
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v) (b:Bridge v)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
noncomputable def lp (p:Cool f):=loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c
end
section
noncomputable def g1:=loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V
structure Small (s:Root v) (b:Bridge v) where
 C1:K[X]
 Z1:K[X]
 cw:f.E*b.W=p.n*C1
 cq:s.V*f.E*v.G=delta S*(C1+lp p)
 gz:f.E*s.g1=f.Δ*Z1
 zd:Z1^2=(D.gj 2*f.E*loc (low D)*loc (off S)*C1).derivative
namespace Small
variable {s:Root v} {b:Bridge v} (h:Small s b)
end Small
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v)
section
noncomputable def F:=C f.μ*(f.E*loc (low D)*loc (off S)*s.ρ)
structure Jet (s:Root v) where
 ZZ:K[X]
 Rr:K[X]
 J:K[X]
 θ:K
 ht:(C θ)^2=C f.γ
 zs:ZZ^2=s.F+Ndom*s.V^4
 zd:ZZ.derivative=C f.μ*J^2
 zr:ZZ=Rr^2+Ndom*J^2
namespace Jet
variable {s:Root v} (j:Jet s)
end Jet
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root.Jet
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable {s:Root v} (j:Jet s)
structure Low (j:Jet s) where
 m:K[X]
 m0:K[X]
 u:K[X]
 t:K[X]
 y:K[X]
 mm:Ndom=m0+m^4
 md:m.derivative.natDegree≤0
 m0d:m0.natDegree<4
 al:p.α=u+m*p.β
 rt:j.Rr=t+m*s.V+m^2*j.J
 qy:p.α*j.J+p.β*s.V=f.Δ*y
namespace Low
variable {j:Jet s} (r:Low j)
end Low
end Twin.Cool.Link.Root.Jet
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
