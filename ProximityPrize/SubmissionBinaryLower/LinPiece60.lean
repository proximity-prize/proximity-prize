import ProximityPrize.SubmissionBinaryLower.LinFixed60
set_option Elab.async false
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
set_option maxHeartbeats 1950000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem hdeg2 (r:f.Rich) (z:K) (hz:z∈S) (D:KerD45Data)
  (a₀:f.a z=D.gj 2) (b₀:f.H*f.b z=D.gj 1) (c₀:f.c z=D.gj 0):
  (j.h z).natDegree+3*f.H.natDegree≤ cost D+6052656:=by
 let p:=r.P z
 let v:=j.A*p^4+f.H*j.B z*p^2+j.Pz z
 have fit:r.J z^3∣v:=by
  have jh:=r.jh z hz
  have jp:=r.jy z hz
  let u:=p+f.msg z
  have h:p=f.msg z+u:=by
   unfold u
   rw[add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have dsp:r.J z^3∣j.A*u^4:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by decide:3≤4)).trans (pow_dvd_pow_of_dvd jp _)) _
  have dp:r.J z^3∣f.H*j.B z*u^2:=by
   rw[pow_succ' _ 2]
   exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
  have m:=dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.local_eq z)) dsp) dp
  convert m using 1
  unfold v
  rw[h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 have eq:f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v:=by
  rw[j.ea z hz,j.eb z hz,j.ec z hz]
  unfold v B Pz
  ring
 have n:j.h z*v≠0:=by rw[←eq];exact r.fn z hz
 have d:=natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain ⟨ax,bx,cx⟩:=degABC D
 rw[←a₀] at ax
 rw[←b₀] at bx
 rw[←c₀] at cx
 have b1:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have b2:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at b1 b2
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
 rw[eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
 have:p.natDegree≤1048575:=r.pd z hz
 have:=r.jd z hz
 norm_num[wY] at c ax bx
 omega
namespace Pencil
variable {j} (p:j.Pencil)
theorem site_dvd52 (A:Finset I):loc A∣Ndom:=by
 rw[show Ndom=loc Finset.univ by unfold Ndom;rfl,←pow_one (loc A)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_univ _)
open AbForce48
theorem extra_hits52 (s:KerD45Syzygy D) (C₀:K[X])
  (qe:s.Q2.comp (X^2)=(loc (off s)*loc (highPlaneSites s))^4*(loc (off s))^4*
   (loc (peaks D)^4*C₀)^2):
  ∃A:Finset I,1477700≤A.card+D.n0+(loc (off s)).natDegree∧loc A∣s.UP*C₀:=by
 let A:=D.Az.filter fun i=>D.k i≠0∧i∉off s
 refine ⟨A,?_,?_⟩
 ·let zeroSet:=Finset.univ.filter fun i=>D.k i=0
  have sub:D.Az⊆A ∪ zeroSet ∪ off s:=by
   intro i hi
   by_cases mem:i∈off s
   ·exact Finset.mem_union_right _ mem
   apply Finset.mem_union_left
   by_cases z:D.k i=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,z,mem⟩)
  have size:1477700≤ D.Az.card:=D.hAz_card
  have h1:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le A zeroSet
  have zd:zeroSet.card=D.n0:=by unfold zeroSet n0;congr 1
  rw[loc_deg,←zd]
  omega
 rw[←pow_one (loc A)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 obtain ⟨ia,kn,out⟩:=Finset.mem_filter.mp hi
 by_cases e:s.isU0 i
 ·exact dvd_mul_of_dvd_left (s.dvd_UP_of_isU0 i ia e) _
 have k:D.k i=1:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun w=>e (Finset.mem_filter.mp w).2⟩)
 have miss (B:Finset I) (n:i∉B):(loc B).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[loc,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h=>n ((BinaryIRSProfile.domain.injective h).symm ▸ hl)
 have d:=s.pow_dvd_Q2_U1 i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have mg:=miss (highPlaneSites s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=miss (peaks D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[qe] at z
 simpa [eval_mul,eval_pow,miss _ out,mg,mp] using z
theorem r_split (hard:f.Hard) (z:K) (hz:z∈S)
  (gr:IsCoprime (p.r z) (Ndom*p.q0)):
  ∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
  u0.natDegree+2*(p.r z).natDegree≤193586∧3*(p.r z).natDegree+(j.h z).natDegree≤414906∧(j.h z).natDegree≤188508∧
  (∀K0:ℕ,K0+212890≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤87400∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤629497)∧
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1212030∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1397400:=by
 intro u0 a0 e0 cop0
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z hz
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z hz,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(cop0.of_mul_right_right.mul_left (gr.of_mul_right_right.pow_left (m:=2)))
 have cp:=(cop0.of_mul_right_left.mul_left (gr.of_mul_right_left.pow_left (m:=2)))
 have nn:a0*u0≠0:=e0 ▸ j.hn z hz
 have un:=right_ne_zero_of_mul nn
 have sr:=pow_ne_zero 2 rn
 obtain ⟨u,eu⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 0))
 obtain ⟨v,ev⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 1))
 obtain ⟨w,ew⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 1*D.gj 0))
 obtain ⟨C0,nc,ic,deg⟩:=split_Q47 s u v w eu.symm ev.symm ew.symm
 obtain ⟨t⟩:=shift47 s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (highPlaneSites s)^2*loc (off s)^4*C0
 have dm:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,←eq]
  exact p.deal_z z hz
 have pl:=p.plane_z z hz s a b
 rw[e0,mul_assoc a0] at dm pl
 have uprod:u0*p.r z^2∣s.UP*m:=k_cover (left_ne_zero_of_mul nn) (mul_ne_zero un sr) dm pl cn
 have cg:=cp.of_isCoprime_of_dvd_right (site_dvd52 (highPlaneSites s))
 have co:=cp.of_isCoprime_of_dvd_right (site_dvd52 (off s))
 have hit:u0*p.r z^2∣s.UP*C0:=by
  apply (cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (highPlaneSites s)^2*loc (off s)^4)
  convert uprod using 1
  unfold m
  ring
 have qe:s.Q2.comp (X^2)=(loc (off s)*loc (highPlaneSites s))^4*(loc (off s))^4*C0^2:=by
  obtain ⟨ab,ac,bc⟩:=native_Wronskians s
  have hh:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,←eu,←ev,←ew,ab,ac,bc]
   unfold delta KerD45Syzygy.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (delta_nonzero s))
  rw[←hh,ic]
  ring
 have pk:loc (peaks D)^8∣C0^2:=by
  have e:=peaks_Q s
  rw[qe] at e
  exact (mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (loc_nonzero _) (loc_nonzero _)))
   (pow_ne_zero _ (loc_nonzero _)))).mp e
 have pk4:loc (peaks D)^4∣C0:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul]
  exact pk
 obtain ⟨C',e⟩:=pk4
 have cn':C'≠0:=right_ne_zero_of_mul (show loc (peaks D)^4*C'≠0 by rw[←e];exact nc)
 rw[e] at qe deg hit
 obtain ⟨A,load,fa⟩:=extra_hits52 s C' qe
 have ca:=cp.of_isCoprime_of_dvd_right (site_dvd52 A)
 have cp3:=cp.of_isCoprime_of_dvd_right (site_dvd52 (peaks D))
 have kept:u0*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at hit
  exact cp3.pow_right.dvd_of_dvd_mul_left hit
 have d:=natDegree_le_of_dvd (ca.mul_dvd kept fa) (mul_ne_zero s.UP_ne_zero cn')
 rw[natDegree_mul (mul_ne_zero un sr) (loc_nonzero _),natDegree_mul un sr,natDegree_pow,
  loc_deg,natDegree_mul s.UP_ne_zero cn'] at d
 have tc:=t.ld
 rw[←natDegree_mul (loc_nonzero _) t.ln,←t.lu] at tc
 rw[natDegree_mul (pow_ne_zero _ (loc_nonzero _)) cn',natDegree_pow,loc_deg,
  show (peaks D).card=D.n3 by unfold peaks n3;congr 1,loc_deg (low D),low_card] at deg
 have hj:=j.hdeg2 rich z hz D a b c
 unfold wY at tc
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨overall,strong,fund,short,gap⟩:=cap
 rw[←a] at fund gap
 have paid:u0.natDegree+2*(p.r z).natDegree+4*D.n3+429130≤2*cost D+2*(D.n0+D.n1)+D.n0:=by omega
 have dc:=(degABC D).1
 rw[←a] at dc
 unfold low51
 clear * - lowd paid dc strong short hh hj overall fund gap
 have hsub:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 refine ⟨by linarith,by linarith,by linarith,?_,by rw[hsub];linarith,by linarith⟩
 intro k ka kd
 constructor <;> linarith
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
structure Good (z:K):Prop where
 mem:z∈S
 cop:IsCoprime (p.r z) f.H
 rn:p.r z≠0
 rem60:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
   u0.natDegree+2*(p.r z).natDegree≤193586
 rg:2*(p.r z).natDegree≤193586
 hr:3*(p.r z).natDegree+(j.h z).natDegree≤414906
 hw:(j.h z).natDegree≤188508
 joint53:(j.h z).natDegree+f.H.natDegree≤2216892
 fund53:∀K0:ℕ,K0+212890≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤87400∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤629497
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree
 pay51:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1212030∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1397400
 aa51:(f.a z).natDegree+f.low51≤345424
 cc51:(f.c z).natDegree+f.low51≤4539724
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3766996≤2*f.H.natDegree
 pp:2*(f.a z).natDegree+5587492≤3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤345424
 py:j.P.natDegree+(j.h z).natDegree+f.low51≤2455692
 pw:j.P.natDegree+(j.h z).natDegree≤2442572
theorem gd:p.g.natDegree≤345424:=by
 by_cases n:j.B₀=0
 ·have u:p.r₀=0:=sq_eq_zero_iff.mp
     ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
  have v:j.B₁≠0:=by
   intro h
   have m:=sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
   have:=p.cop
   rw[u,m] at this
   exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
  exact (natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
 exact (natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
theorem qn:p.q0≠0:=by
 intro e
 obtain ⟨T,te⟩:=(derivative_eq_zero_iff_sq _).mp e
 have d:f.H∣T^2:=by rw[←te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have div:f.H∣j.A*p.g:=by
  apply (mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,←sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have cap:=(natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
theorem pair_r (hq:q=1∨q=2) {y z:K} (h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have unit:=zc47_unit hq h
 have en:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=zc47 q y-zc47 q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[←e,sq] at unit
  exact isUnit_of_mul_isUnit_left unit
 exact Span47.coprime_labels p.cop en
theorem clean (hq:q=1∨q=2) (T:Finset K) (u:K[X]) (un:u≠0):
  ∃ U⊆T,T.card≤ U.card+u.natDegree∧∀ z∈U,IsCoprime (p.r z) u:=by
 have good {z y:K} (h:z≠y) {X₀:K[X]} (_d:X₀∣u)
   (z0:X₀∣p.r z) (y0:X₀∣p.r y):=(p.pair_r hq h).isUnit_of_dvd' z0 y0
 obtain ⟨U,sub,sz,e⟩:=Span47.generic_labels un p.r T good
 exact ⟨U,sub,sz,fun z hz=> (e z hz).symm⟩
theorem p_count (hard:f.Hard) (hq:q=1∨q=2):
  (S.filter fun z=> (min 2442572 (2455692-f.low51))< j.P.natDegree+(j.h z).natDegree).card≤3:=by
 let T:=S.filter fun z=> (min 2442572 (2455692-f.low51))< j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3< T.card at h
 obtain ⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=> (j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0< T.card))
 have n:j.P≠0:=by
  intro e
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  unfold low51 at v
  omega
 have cap (y:K) (hy:y∈T):
   (cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree≤ f.H.natDegree+(min 2442572 (2455692-f.low51))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain ⟨_,_,rich,rt⟩:=hard
  obtain ⟨_,D,s,_,_,cy,h,cap,_,_⟩:=rt y u
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have c:=(degABC D).2.2
  rw[←cy] at c
  norm_num[wY] at c
  have:=cap.1
  have:=cap.2.1
  unfold low51
  have eq:cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y:=by unfold cubic47 Pz;ring
  rw[eq]
  by_cases v:j.Pz y=0
  ·simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(cubic47_deg hq (by omega:4≤ T.card) cap).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
theorem good_many (hard:f.Hard) (hq:q=1∨q=2) (hs:70000000≤ S.card):
  ∃ U:Finset K,S.card≤ U.card+10000000∧∀z∈U,p.Good z:=by
 obtain ⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero ndomN p.qn)
 let B:=S.filter fun z=> (min 2442572 (2455692-f.low51))< j.P.natDegree+(j.h z).natDegree
 refine ⟨U \ B,?_,?_⟩
 ·have bc:B.card≤3:=p_count (j:=j) hard hq
  have gh:U.card≤(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree≤_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add locator_degree.le qd)
  omega
 intro z hz
 obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have all:=p.r_split hard z t (gr z u)
 obtain ⟨rg,hr,hw,fund,pay⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5587492≤3*f.H.natDegree:=by
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[a]
  have:=cap.2.1
  have:=cap.1
  have:=(degABC D).1
  omega
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3766996≤2*f.H.natDegree:=by
  have:=f.hd
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=cap.2.1
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have a51:=(degABC D).1
 have c51:=(degABC D).2.2
 rw[←a] at a51
 rw[←c] at c51
 unfold wY at c51
 have b51:=cap.1
 have joint53:(j.h z).natDegree+f.H.natDegree≤2216892:=by
  have hj:=j.hdeg2 rich z t D a b c
  have:=cap.2.1
  have:=cap.1
  omega
 have bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1
  rw[←a] at cc
  unfold low51
  omega
 have lim:j.P.natDegree+(j.h z).natDegree≤min 2442572 (2455692-f.low51):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have:=f.hd
 unfold low51 at lim
 refine ⟨t,cp,rn,fun _ _ a b=>(all _ _ a b).1,rg,hr,hw,joint53,fund,bg53,pay,by unfold low51;omega,by unfold low51;omega,bg2,pp,bd,by unfold low51;omega,by omega⟩
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree≤(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.Good z):(p.xh z).natDegree≤263974:=by
 have:=hz.bg
 have:=hz.hw
 have:=hz.rg
 have:=hz.hr
 apply natDegree_mul_le.trans
 omega
theorem Ld {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree≤1393998:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg
 omega
theorem Ld51 {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+650000≤f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg2
 omega
end
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 1950000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
theorem joint60 (hard:f.Hard) {z:K} (hz:p.Good z):
 (f.a z).natDegree+2*f.low51≤358540 ∧
 (f.c z).natDegree+2*f.low51≤4552840 ∧
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤358540:=by
 obtain ⟨_,_,_,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,_⟩:=rt z hz.mem
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[←a] at a1
 rw[←c] at c1
 rw[←b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 have:=cap.2.1
 have:=cap.1
 unfold wY at b1 c1
 unfold low51
 omega
theorem ld60 (hard:f.Hard) {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.low51≤1407116:=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.joint60 hard hz).2.2
 omega
open Twin
theorem net64 (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  6*(j.h z).natDegree+(core47 (f.a z)).natDegree≤608448+6*f.low51+2*B.natDegree∧
  100*u.natDegree≤7255793+69*f.low51:=by
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,forced⟩:=rt z hz.mem
 have nn:B*u≠0:=eu ▸ j.hn z hz.mem
 have eqh:=congrArg natDegree eu
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at eqh
 have du:u∣D.f1.eval D.P:=by
  rw[fp_eq,←a,←b,←c,j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem,eu]
  refine ⟨B*(j.A*D.P^4+f.H*(j.B₀+zc47 q z*j.B₁)*D.P^2+
    (j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁)),by ring⟩
 obtain ⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[←er];exact D.f1_eval_P_ne_zero
 have val (i:I) (hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.pow_dvd_f1_eval_P i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   cop.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣Ndom by rw[show Ndom=loc Finset.univ by unfold Ndom;rfl];exact loc_factor i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   R (right_ne_zero_of_mul nr) _ val
 have sa:D.a1+3*D.a2+5*D.a3≤R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3≤D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have charge:u.natDegree+238800+2*D.n3≤cost D+3*D.n0+2*D.n1:=by
  have top:=D.natDegree_f1_eval_P_le
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at top
  have sz:1477700≤D.Az.card:=D.hAz_card
  have cnt:=D.a_sum_eq_card
  have lim:=D.a_le_n
  clear * - sa top sz cnt lim forced
  unfold cost wY at *
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have hj:=j.hdeg2 rich z hz.mem D a b c
 have paid:u.natDegree+2*(p.r z).natDegree≤193586:=hz.rem60 _ _ eu cop
 obtain ⟨overall,strong,fund,short,gap⟩:=cap
 have l:f.low51=D.n0+D.n1:=by unfold low51;omega
 rw[l]
 have da:=(degABC D).1
 rw[←a] at da fund gap
 have gcd:=deggcd47 _ (f.an z hz.mem)
 clear * - hh hj eqh charge strong short overall lowd da fund gap gcd
 constructor <;> linarith
private theorem gcd_charge65 {F:Type*} [Field F] [CharP F 2] (P B R:F[X]) (an:P≠0)
 (ba:B∣P) (br:B∣R^2):core47 P≠0∧B^2∣R^2*core47 P:=by
 have cg:core47 P≠0:=by
  intro o
  have x:core47 P∣P:=EuclideanDomain.gcd_dvd_left P P.derivative
  rw[o,zero_dvd_iff] at x
  exact an x
 have bx:B^2∣R^2*core47 P:=by
  obtain ⟨L,el⟩:=br
  have dl:B∣B.derivative*L:=by
   have e:=congrArg derivative el
   rw[derivative_square,derivative_mul] at e
   exact (dvd_add_left (dvd_mul_right B _)).mp (by rw[←e];exact dvd_zero _)
  have da:B∣P.derivative*L:=by
   obtain ⟨U,eu⟩:=ba
   rw[eu,derivative_mul,add_mul,mul_right_comm B.derivative]
   exact dvd_add (dvd_mul_of_dvd_left dl _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw[el,mul_assoc,sq B]
  apply mul_dvd_mul_left
  rw[mul_comm L,core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm P.derivative]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ba _) _) (dvd_mul_of_dvd_left da _)
 exact ⟨cg,bx⟩
set_option maxHeartbeats 4800000 in
theorem short60 (hard:f.Hard) {z:K} (hz:p.Good z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.low51≤1407116+(j.h z).natDegree)
 (td:T.natDegree+f.low51≤358540+(j.h z).natDegree)
 (B u:K[X]) (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0))
 (bt:B∣T) (bn:B∣f.H*N) (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain ⟨m,me⟩:=j.local_eq z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 let R:=T^4*m+j.A*f.H*J^2+j.B z*T^2*J
 have dvd:W=f.H^3*R:=by
  unfold W R
  rw[F,E]
  linear_combination T^4*me
 have bj:B∣f.H^2*J:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  have b2:B^2∣f.H^4*J:=by
   rw[show f.H^4*J=f.H^2*(f.H^2*J) by ring,←e,mul_add,←mul_pow]
   exact dvd_add (pow_dvd_pow_of_dvd bn _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd bt _) _) _)
  rw[show (f.H^2*J)^2=f.H^4*J*J by ring]
  exact dvd_mul_of_dvd_left b2 _
 have br:B∣R^2:=by
  unfold R
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  refine dvd_add (dvd_add ?_ ?_) ?_
  ·exact (dvd_mul_of_dvd_left (bt.trans (dvd_pow_self _ (by decide:4≠0))) _).trans
     (dvd_pow_self _ (by decide:2≠0))
  ·rw[show (j.A*f.H*J^2)^2=f.H^2*J*(j.A^2*J^3) by ring]
   exact dvd_mul_of_dvd_left bj _
  ·exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
     (bt.trans (dvd_pow_self _ (by decide:2≠0))) _) _).trans (dvd_pow_self _ (by decide:2≠0))
 have n:W≠0:=by
  intro w
  apply f.noRoot z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have an:=f.an z hz.mem
 have ba:B∣f.a z:=by rw[j.ea z hz.mem,eu];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
 obtain ⟨cg,bx⟩:=gcd_charge65 _ B R an ba br
 have d:(f.H^3)^2*B^2∣W^2*core47 (f.a z):=by
  rw[dvd,mul_pow,mul_assoc];exact mul_dvd_mul_left _ bx
 have top:=natDegree_le_of_dvd d (mul_ne_zero (pow_ne_zero 2 n) cg)
 have nb:B≠0:=left_ne_zero_of_mul (eu ▸ j.hn z hz.mem:B*u≠0)
 rw[natDegree_mul (pow_ne_zero _ (pow_ne_zero _ f.hn)) (pow_ne_zero 2 nb),natDegree_mul (pow_ne_zero 2 n) cg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at top
 have saved:=(p.net64 hard hz B u eu cop).1
 obtain ⟨ad,cd,bb⟩:=p.joint60 hard hz
 have aa:=hz.joint53
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at ad
 have a:2*(j.A*N^4).natDegree+(core47 (f.a z)).natDegree<6*f.H.natDegree+2*B.natDegree:=by
  apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 natDegree_mul_le) _)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree+(core47 (f.a z)).natDegree<6*f.H.natDegree+2*B.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[←p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree+(core47 (f.a z)).natDegree<6*f.H.natDegree+2*B.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at cd
  apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 natDegree_mul_le) _)
  rw[natDegree_pow]
  omega
 have d1:=natDegree_add_le (j.A*N^4) (f.H*j.B z*T^2*N^2)
 have d2:=natDegree_add_le (j.A*N^4+f.H*j.B z*T^2*N^2) (j.Pz z*T^4)
 unfold W at top
 omega
