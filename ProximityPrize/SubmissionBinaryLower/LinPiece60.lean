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
  (j.h z).natDegree+3*f.H.natDegree≤ cost D+6052176:=by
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
  ∃A:Finset I,1477860≤A.card+D.n0+(loc (off s)).natDegree∧loc A∣s.UP*C₀:=by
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
  have size:1477860≤ D.Az.card:=D.hAz_card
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
  (u0.natDegree+2*(p.r z).natDegree≤191115 ∧
    2*(j.h z).natDegree+u0.natDegree≤334000+3*f.low51)∧3*(p.r z).natDegree+(j.h z).natDegree≤403999∧(j.h z).natDegree≤174580∧
  (∀K0:ℕ,K0+212890≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤87400∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤629497)∧
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1195290∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1377282:=by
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
 obtain ⟨overall,strong,fund,⟨short,weight⟩,gap⟩:=cap
 rw[←a] at fund gap
 have paid:u0.natDegree+2*(p.r z).natDegree+4*D.n3+429290≤2*cost D+2*(D.n0+D.n1)+D.n0:=by omega
 have dc:=(degABC D).1
 rw[←a] at dc
 unfold low51
 have ud:=natDegree_le_of_dvd (show u0∣j.h z by rw[e0];exact dvd_mul_left _ _) (j.hn z hz)
 clear * - lowd paid ud dc strong short weight hh hj overall fund gap
 have hsub:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 refine ⟨⟨by linarith,by rw[hsub];linarith⟩,by linarith,by linarith,?_,by rw[hsub];linarith,by linarith⟩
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
   u0.natDegree+2*(p.r z).natDegree≤191115
 rem63:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
    2*(j.h z).natDegree+u0.natDegree≤334000+3*f.low51
 rg:2*(p.r z).natDegree≤191115
 hr:3*(p.r z).natDegree+(j.h z).natDegree≤403999
 hw:(j.h z).natDegree≤174580
 joint53:(j.h z).natDegree+2*f.H.natDegree≤4296358
 fund53:∀K0:ℕ,K0+212890≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤87400∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤629497
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree
 pay51:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1195290∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1377282
 aa51:(f.a z).natDegree+f.low51≤341334
 cc51:(f.c z).natDegree+f.low51≤4535634
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3780446≤2*f.H.natDegree
 pp:2*(f.a z).natDegree+5597789≤3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤341334
 py:j.P.natDegree+(j.h z).natDegree+f.low51≤2449481
 pw:j.P.natDegree+(j.h z).natDegree≤2438482
theorem gd:p.g.natDegree≤341334:=by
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
  (S.filter fun z=> (min 2438482 (2449481-f.low51))< j.P.natDegree+(j.h z).natDegree).card≤3:=by
 let T:=S.filter fun z=> (min 2438482 (2449481-f.low51))< j.P.natDegree+(j.h z).natDegree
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
   (cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree≤ f.H.natDegree+(min 2438482 (2449481-f.low51))-(j.h z).natDegree:=by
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
 let B:=S.filter fun z=> (min 2438482 (2449481-f.low51))< j.P.natDegree+(j.h z).natDegree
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
 obtain ⟨⟨rg,_⟩,hr,hw,fund,pay⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5597789≤3*f.H.natDegree:=by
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
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3780446≤2*f.H.natDegree:=by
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
 have joint53:(j.h z).natDegree+2*f.H.natDegree≤4296358:=by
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
 have lim:j.P.natDegree+(j.h z).natDegree≤min 2438482 (2449481-f.low51):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have:=f.hd
 unfold low51 at lim
 refine ⟨t,cp,rn,fun _ _ a b=>(all _ _ a b).1.1,fun _ _ a b=>(all _ _ a b).1.2,rg,hr,hw,joint53,fund,bg53,pay,by unfold low51;omega,by unfold low51;omega,bg2,pp,bd,by unfold low51;omega,by omega⟩
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree≤(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.Good z):(p.xh z).natDegree≤251053:=by
 have:=hz.bg
 have:=hz.hw
 have:=hz.rg
 have:=hz.hr
 apply natDegree_mul_le.trans
 omega
theorem Ld {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree≤1389908:=by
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
 (f.a z).natDegree+2*f.low51≤352333 ∧
 (f.c z).natDegree+2*f.low51≤4546633 ∧
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤352331:=by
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
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.low51≤1400906:=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.joint60 hard hz).2.2
 omega
theorem chargeB63 {B R:K[X]} (hit:f.H^3∣B^4*R):
  f.H^3*B∣B^4*R:=by
 obtain ⟨G,d,t,_,cp,eH,eB⟩:=Span47.split_pair (B:=B) (Or.inl f.hn)
 have gb:G∣B:=⟨t,eB⟩
 have dg:IsCoprime d G:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have db:IsCoprime d B:=by rw[eB];exact dg.mul_right cp
 have dv:d^3∣B^4*R:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 3).trans hit
 have dr:d^3∣R:=(show IsCoprime (d^3) (B^4) from db.pow_left.pow_right).dvd_of_dvd_mul_left dv
 have x:f.H^3∣B^3*R:=by rw[eH,mul_pow];exact mul_dvd_mul (pow_dvd_pow_of_dvd gb 3) dr
 rw[show B^4*R=B^3*R*B by ring]
 exact mul_dvd_mul_right x B
theorem short60 (hard:f.Hard) {z:K} (hz:p.Good z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.low51≤1400906+(j.h z).natDegree)
 (td:T.natDegree+f.low51≤352333+(j.h z).natDegree)
 (B:K[X]) (bn:B≠0) (bn0:B∣N) (bt:B∣T)
 (bill:3*(j.h z).natDegree≤334000+3*f.low51+B.natDegree)
 (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain ⟨m,me⟩:=j.local_eq z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 have dvd:f.H^3∣W:=by
  refine ⟨T^4*m+j.A*f.H*J^2+j.B z*T^2*J,?_⟩
  unfold W
  rw[F,E]
  linear_combination T^4*me
 have n:W≠0:=by
  intro w
  apply f.noRoot z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have full:f.H^3*B∣W:=by
  obtain ⟨m,em⟩:=bn0
  obtain ⟨t,et⟩:=bt
  have eq:W=B^4*(j.A*m^4+f.H*j.B z*t^2*m^2+j.Pz z*t^4):=by
   unfold W
   rw[em,et]
   ring
  rw[eq] at dvd ⊢
  exact chargeB63 (f:=f) dvd
 have top:=natDegree_le_of_dvd full n
 rw[natDegree_mul (pow_ne_zero _ f.hn) bn,natDegree_pow] at top
 obtain ⟨ad,cd,bb⟩:=p.joint60 hard hz
 have aa:=hz.joint53
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at ad
 have a:(j.A*N^4).natDegree<3*f.H.natDegree+B.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  omega
 have b:(f.H*j.B z*T^2*N^2).natDegree<3*f.H.natDegree+B.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[←p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:(j.Pz z*T^4).natDegree<3*f.H.natDegree+B.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at cd
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  omega
 exact top.not_gt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a b)) c))
