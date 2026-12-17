import ProximityPrize.SubmissionBinaryLower.BlockDarbouxLocalTilt51
import ProximityPrize.SubmissionBinaryLower.InfSharp51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
namespace Mirror51

section
def At (D:KerD45Data) (W T:ℕ):Prop:=
  (T+W)%2=0 ∧
  (∀j,(h D).coeff (2*j)≠0→((h D).coeff (2*j)).natDegree+2*j*W≤ T) ∧
  (∀j,(f D).coeff (2*j)≠0→((f D).coeff (2*j)).natDegree+2*j*W+2≤ T+W)

theorem native (D:KerD45Data) (j:ℕ):
    (f D).coeff (2*j+1)=((h D).coeff (2*j)).derivative ∧
    ((f D).coeff (2*j)).derivative=0∧(h D).coeff (2*j+1)=0:=by
   simp only [N47.h,N47.f,coeff_map,coe_mapRingHom,derivative_map,(Native_eq47 D j).1,
     (Native_eq47 D j).2.1,(Native_eq47 D j).2.2,Polynomial.map_zero,and_self]

variable {W T:ℕ}
theorem At.caps (s:At D W T):
    WeightedCap W T (h D)∧WeightedCap W (T+W-1) (f D):=by
   constructor
   · intro j hn
     rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
     · rw [←two_mul] at e
       subst j
       exact s.2.1 k hn
     · rw [e,(native D k).2.2] at hn
       contradiction
   intro j fn
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   · rw [←two_mul] at e
     subst j
     have:=s.2.2 k fn
     omega
   rw [e,(native D k).1] at fn ⊢
   have n:((h D).coeff (2*k)).natDegree≠0:=fun v=>fn (derivative_of_natDegree_zero v)
   have:=natDegree_derivative_lt n
   have a:=(s.2.1 k (fun v=>n (by rw [v,natDegree_zero])))
   rw [add_mul,one_mul]
   omega

theorem At.large (s:At D W T) (ct:ChartNative47 D):4*W≤ T:=by
   have hn:(h D).coeff 4≠0:=by
     rw [←ct.hc]
     exact leadingCoeff_ne_zero.mpr (fun z=>by have:=ct.hc;rw[z,natDegree_zero] at this;omega)
   exact (Nat.le_add_left _ _).trans (s.2.1 2 hn)

theorem At.floor (s:At D W T) (ct:ChartNative47 D) (hw:1048575≤ W):H D≤ T:=by
   obtain ⟨a,b⟩:=s.caps
   have low:5242875≤ D.W_F+1:=D.hWF_lo
   have eq:H D+1048574=D.W_F:=by unfold H;omega
   by_contra! hi
   have hsmall:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
     intro j hn
     have k:=a j (by rw [h,coeff_map,coe_mapRingHom];exact map_ne_zero hn)
     rw [h,coeff_map,coe_mapRingHom,natDegree_map] at k
     have:=Nat.mul_le_mul_left j hw
     omega
   have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
     intro j hn
     rw [coeff_divX] at hn ⊢
     have k:=b (j+1) (by rw [f,coeff_map,coe_mapRingHom];exact map_ne_zero hn)
     rw [f,coeff_map,coe_mapRingHom,natDegree_map,add_mul,one_mul] at k
     have:=Nat.mul_le_mul_left j hw
     omega
   rcases ct.inf with t|t
   · obtain ⟨j,jn,top⟩:=primitive_weight47 _ _ ct.fw t
     have nj:=jn
     rw [f,coeff_map,coe_mapRingHom,natDegree_map] at top
     rw [f,coeff_map,coe_mapRingHom] at nj
     cases j with
     | zero=>
       have:=native_top51 D tail hsmall
       omega
     | succ j=>
       have h:=tail j (by rw [coeff_divX];exact fun e=>nj (by rw[e,Polynomial.map_zero]))
       rw [coeff_divX] at h
       rw [Nat.succ_mul] at top
       omega
   · obtain ⟨j,jn,top⟩:=primitive_weight47 _ _ ct.hw t
     have k:=a j jn
     have:=Nat.mul_le_mul_left j hw
     omega

theorem upper (ct:ChartNative47 D) (ix:ℕ):
    ∃ T:ℕ,At D (1048575+ix) T∧T≤ H D+4*ix+2:=by
   let T:=H D+4*ix+1+(H D+4*ix+1+(1048575+ix))%2
   have q:H D+4*ix+1≤ T∧T≤ H D+4*ix+2:=by unfold T;omega
   refine ⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
   · intro j n
     have d:=le_natDegree_of_ne_zero n
     have:=ct.hc
     have m:=Nat.mul_le_mul_right ix (show 2*j≤4 by omega)
     have:=ct.hw _ n
     rw [Nat.mul_add (2*j) 1048575 ix]
     rw [←add_assoc]
     exact (Nat.add_le_add this m).trans ((Nat.le_succ _).trans q.1)
   intro j n
   have d:=le_natDegree_of_ne_zero n
   have:=ct.fc
   have m:=Nat.mul_le_mul_right ix (show 2*j≤4 by omega)
   have:=ct.fw _ n
   rw [Nat.mul_add (2*j) 1048575 ix]
   unfold H at *
   omega

end
section
variable {W T:ℕ}
theorem atcast (n W:ℕ) (s:(n+W)%2=0):(n:L)=(W:L):=by
   obtain ⟨j,e⟩:=Nat.even_iff.mpr s
   have u:=congrArg (fun a:ℕ=>(a:L)) e
   simp only [Nat.cast_add,CharTwo.add_self_eq_zero] at u
   exact (eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)

theorem flip (a:L[X]) (n W:ℕ) (s:(n+W)%2=0) (k:a.natDegree≤ n):
   X*(reflect n a).derivative=reflect (n-1) a.derivative+C (W:L)*reflect n a:=by
   by_cases n0:n=0
   · have k0:a.natDegree=0:=by omega
     have e:reflect n a=a:=by
       rw [n0,eq_C_of_natDegree_eq_zero k0]
       simp
     rw [← atcast n W s,e,derivative_of_natDegree_zero k0,n0]
     simp
   rw [derivative_at_infinity a n (by omega) k,atcast n W s]
   linear_combination -(reflect n a)*CharTwo.add_self_eq_zero (C (W:L))

theorem bump (a:L[X]) (n:ℕ) (k:a.natDegree≤ n):
   X*reflect n a=reflect (n+1) a:=by
   have z:=reflect_mul a (1:L[X]) k (show (1:L[X]).natDegree≤1 by simp)
   rw [mul_one,reflect_one,pow_one,mul_comm (reflect n a)] at z
   exact z.symm

def top (D:KerD45Data) (W T j:ℕ):=
   reflect (T-2*j*W) ((h D).coeff (2*j))
def bot (D:KerD45Data) (W T j:ℕ):=
   reflect (T+W-2*j*W-2) ((f D).coeff (2*j))
def curve (D:KerD45Data) (W T:ℕ):Curve L:=
   ⟨top D W T 2,top D W T 1,top D W T 0,bot D W T 2,bot D W T 1,bot D W T 0⟩

theorem top_rev (s:At D W T) (j:ℕ):
   X*(top D W T j).derivative=reflect (T+W-1-(2*j+1)*W) ((f D).coeff (2*j+1))+
     C (W:L)*top D W T j:=by
   rw [(native D j).1,top]
   by_cases n:(h D).coeff (2*j)=0
   · simp [n]
   have b:=s.2.1 j n
   have e:=s.1
   rw [add_mul,one_mul,show T+W-1-(2*j*W+W)=T-2*j*W-1 by omega]
   apply flip
   · rw [mul_assoc] at b ⊢
     omega
   omega

theorem bot_rev (s:At D W T) (j:ℕ):
   X*bot D W T j=reflect (T+W-1-2*j*W) ((f D).coeff (2*j)):=by
   unfold bot
   by_cases n:(f D).coeff (2*j)=0
   · simp [n]
   have b:=s.2.2 j n
   rw [bump _ _ (by omega),show T+W-2*j*W-2+1=T+W-1-2*j*W by omega]

end
section
theorem spare (a:L[X]) (n:ℕ) (k:a.natDegree≤ n) (nz:a≠0)
    (e:(reflect n a).eval 0=0) (f:(reflect n a).derivative.eval 0=0):
    a.natDegree+2≤ n:=by
   have q:a.coeff a.natDegree≠0:=leadingCoeff_ne_zero.mpr nz
   by_contra! p
   rcases eq_or_lt_of_le k with r|r
   · apply q
     have u:(reflect n a).coeff 0=0:=by simpa only [coeff_zero_eq_eval_zero] using e
     rw [coeff_reflect,revAt_le (Nat.zero_le n),Nat.sub_zero,←r] at u
     exact u
   apply q
   have u:((reflect n a).derivative).coeff 0=0:=by simpa only [coeff_zero_eq_eval_zero] using f
   rw [coeff_derivative,Nat.zero_add,Nat.cast_zero,zero_add,mul_one,coeff_reflect,
     revAt_le (by omega:1≤ n),show n-1=a.natDegree by omega] at u
   exact u

theorem rev_even (a:L[X]) (n:ℕ) (k:a.natDegree≤ n) (e:n%2=0) (d:a.derivative=0):
   (reflect n a).derivative=0:=by
   have r:=flip a n 0 (by omega) k
   rw [d,reflect_zero,Nat.cast_zero,map_zero,zero_mul,add_zero] at r
   exact (mul_eq_zero.mp r).resolve_left X_ne_zero

end
section
variable {W T:ℕ}
theorem coeff_h (ct:ChartNative47 D) (j:ℕ):
   ((curve D W T).h).coeff (2*j)=top D W T j:=by
   by_cases bj:j≤2
   · interval_cases j <;> simp [curve,Curve.h,coeff_C]
   · have k:(h D).natDegree<2*j:=by have:=ct.hc;omega
     simp [Curve.h,coeff_C,top,coeff_eq_zero_of_natDegree_lt k,
       show j≠0 by omega,show j≠1 by omega,show 2*j≠4 by omega]

theorem coeff_hz (D:KerD45Data) (j:ℕ):
   ((curve D W T).h).coeff (2*j+1)=0:=by
   simp [Curve.h,coeff_C,show 2*j≠3 by omega,show 2*j≠1 by omega]

theorem coeff_f (ct:ChartNative47 D) (j:ℕ):
   ((curve D W T).f).coeff (2*j)=bot D W T j ∧
   ((curve D W T).f).coeff (2*j+1)=(top D W T j).derivative:=by
   by_cases bj:j≤2
   · interval_cases j <;> simp [curve,Curve.f,coeff_C]
   · have k:(h D).natDegree<2*j:=by have:=ct.hc;omega
     have r:(f D).natDegree<2*j:=by have:=ct.fc;omega
     rw [top,bot,coeff_eq_zero_of_natDegree_lt r,coeff_eq_zero_of_natDegree_lt k,
       reflect_zero,reflect_zero,map_zero]
     simp [Curve.f,coeff_C,coeff_X,show 1≠2*j by omega,show j≠0 by omega,show j≠1 by omega,
       show 2*j≠0 by omega,show 2*j≠1 by omega,show 2*j≠3 by omega,
       show 2*j≠4 by omega,show 2*j≠5 by omega]

end
section
variable {W T:ℕ}
theorem mirror_h (ct:ChartNative47 D) (W T:ℕ):
   (curve D W T).h=infinityChart W T (h D):=by
   apply Polynomial.ext
   intro i
   rw [infinity_coeff]
   rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
   · rw [←two_mul] at e
     rw [e,coeff_h ct,top]
   rw [e,coeff_hz,(native D j).2.2,reflect_zero]

theorem mirror_f (ct:ChartNative47 D) (s:At D W T):
   C X*(curve D W T).f=infinityChart W (T+W-1) (f D)+C (C (W:L))*X*(curve D W T).h:=by
   apply Polynomial.ext
   intro i
   rw [coeff_C_mul,coeff_add,infinity_coeff,mul_assoc,coeff_C_mul]
   rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
   · rw [←two_mul] at e
     rw [e,(coeff_f ct j).1,bot_rev s]
     have z:(X*(curve D W T).h).coeff (2*j)=0:=by
       cases j with
       | zero=>simp
       | succ j=>rw [show 2*(j+1)=2*j+1+1 by omega,coeff_X_mul,coeff_hz]
     rw [z,mul_zero,add_zero]
   rw [e,(coeff_f ct j).2,coeff_X_mul,coeff_h ct,top_rev s]

theorem mirror_a (ct:ChartNative47 D) (W T:ℕ):(curve D W T).a≠0:=by
   change top D W T 2≠0
   rw [top,Ne,reflect_eq_zero_iff,show 2*2=4 by decide,←ct.hc]
   exact leadingCoeff_ne_zero.mpr (fun z=>by have:=ct.hc;rw[z,natDegree_zero] at this;omega)

end
section
variable {W T:ℕ}
theorem decrease (ct:ChartNative47 D) (s:At D W T)
    (w:1048575≤ W) (z:¬(curve D W T).Prim):At D W (T-2):=by
   have h:=s.large ct
   have t:=s.1
   have q:=not_or.mp z
   have c (p:BiPoly L) (e:residue p=0) (j:ℕ):(p.coeff j).eval 0=0:=by
     simpa only [residue,coeff_map,coe_evalRingHom,coeff_zero] using congrArg (fun r:L[X]=>r.coeff j) e
   refine ⟨by omega,?_,?_⟩
   · intro j n
     have a:=c _ (not_not.mp q.2) (2*j)
     have b:=c _ (not_not.mp q.1) (2*j+1)
     rw [coeff_h ct] at a
     rw [(coeff_f ct j).2] at b
     have k:=s.2.1 j n
     have:=spare _ (T-2*j*W) (by omega) n a b
     omega
   intro j n
   have a:=c _ (not_not.mp q.1) (2*j)
   rw [(coeff_f ct j).1] at a
   have k:=s.2.2 j n
   have b:=rev_even _ (T+W-2*j*W-2) (by omega) (by rw [mul_assoc] at k ⊢;omega) (native D j).2.1
   have u:=spare _ (T+W-2*j*W-2) (by omega) n a (by rw [b,eval_zero])
   omega

theorem least (ct:ChartNative47 D) (ix:ℕ):
   let W:=1048575+ix
   ∃T:ℕ,At D W T∧T≤ H D+4*ix+2∧(curve D W T).Prim:=by
   intro W
   obtain ⟨m,e,k⟩:=upper ct ix
   have ex:∃T,At D W T:=⟨m,e⟩
   have u:=Nat.find_spec ex
   refine ⟨_,u,(Nat.find_min' ex e).trans k,?_⟩
   by_contra x
   have q:=Nat.find_min' ex (decrease ct u (by unfold W;omega) x)
   have b:=u.large ct
   unfold W at b
   omega

end
section
variable {W T:ℕ}
theorem mirror_res (ct:ChartNative47 D) (s:At D W T)
    (w:1048575≤ W):
   let v:=curve D W T
   resultant v.f v.h 5 4≠0∧rootMultiplicity 0 (resultant v.f v.h 5 4)+
     (resultant47 D).natDegree+16*W+8 ≤9*T:=by
   intro v
   let d:=9*T-16*W-4
   have b:=s.large ct
   have y:(T+W-1)*4+T*5=d+W*(5*4):=by unfold d;omega
   obtain ⟨hc,fc⟩:=s.caps
   have cap:(resultant47 D).natDegree≤ d:=by
     have k:=B6401KerD2.natDegree_resultant_le_wdegBi W (T+W-1) T 5 4 (f D) (h D)
       ((tight_weight47 _ _ _).mp fc) ((tight_weight47 _ _ _).mp hc) ct.fc ct.hc.le
     unfold resultant47
     unfold d
     omega
   have eq:X^4*resultant v.f v.h 5 4=reflect d (resultant47 D):=by
     have g:=infinity_resultant (f D) (h D) W (T+W-1) T 5 4 d fc hc cap y
     have hd:(curve D W T).h.natDegree≤4:=by
       rw [mirror_h ct]
       exact (infinity_ordinate _ _ _).trans ct.hc.le
     have deg:(C (C (W:L))*X).natDegree+4≤5:=by
       have t:=natDegree_mul_le (p:=C (C (W:L))) (q:=X)
       rw [natDegree_C,natDegree_X] at t
       omega
     rw [←resultant_C_mul_left,mirror_f ct s,mul_comm (C (C _)*X),resultant_add_mul_left _ _ _ _ _ deg hd,
       mirror_h ct]
     exact g
   have n:X^4*resultant v.f v.h 5 4≠0:=by
     rw [eq,Ne,reflect_eq_zero_iff]
     exact ct.rn
   have t:=rootMultiplicity_mul (x:=0) n
   have p:rootMultiplicity 0 ((X:L[X])^4)=4:=by
     simpa only [reflect_one,natDegree_one,Nat.sub_zero] using
       reflection_order 1 4 (one_ne_zero:(1:L[X])≠0) (by simp)
   rw [eq,reflection_order _ _ ct.rn cap,p] at t
   unfold d resultant47 at *
   exact ⟨right_ne_zero_of_mul n,by omega⟩

end
end Mirror51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
namespace Mirror51

end Mirror51
open Mirror51

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
