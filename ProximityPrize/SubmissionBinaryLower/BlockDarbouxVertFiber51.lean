import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushSignal51
set_option linter.all false



set_option Elab.async false
section
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Jet51
variable {h f A B g p:L[X][X]}
section
theorem quartic_bez (a b c u v z:L[X]) (p:u^2=(a*c).derivative)
  (q:v^2=(a*b).derivative) (r:z^2=(b*c).derivative) (n:u^2+v*z≠0):
  ∃t:L[X],t≠0∧∃m l:L[X][X],C t=quartic a b c*m+dXBi (quartic a b c)*l:=by
  have e (x y s:L[X]) (a:s^2=(x*y).derivative):
    (C s:L[X][X])^2=C x*C y.derivative-C x.derivative*C y:=by
   rw[←map_pow,a,derivative_mul,map_add,map_mul,map_mul,CharTwo.sub_eq_add,add_comm]
  have p':=e a c u p
  have q':=e a b v q
  have r':=e b c z r
  let T:L[X][X]:=C u^2-C v^2*X^2
  refine ⟨(u^2+v*z)*(u^2-v*z),mul_ne_zero n (by rw[CharTwo.sub_eq_add];exact n),
   C b.derivative*C v^2-C a.derivative*T,C a*T-C b*C v^2,?_⟩
  rw[quartic_dx,map_mul,map_add,map_sub,map_pow,map_mul]
  rw[show (C u^2+C v*C z)*(C u^2-C v*C z)=
    (C u^2)^2-(C v:L[X][X])^2*C z^2 by ring]
  unfold T quartic
  rw[p',q',r']
  ring
end
section
theorem quartic_mid (a b c:L[X]):
  hasseDeriv 2 (quartic a b c)=C b:=by
  rw[quartic,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,map_add,map_add,
    hasseDeriv_monomial,hasseDeriv_monomial,hasseDeriv_C _ _ (by decide),
    CharTwo.natCast_eq_mod (Nat.choose 4 2),show Nat.choose 4 2%2=0 by decide,
    Nat.cast_zero,zero_mul,monomial_zero_right,zero_add,add_zero,show Nat.choose 2 2=1 by decide,Nat.cast_one,one_mul]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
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
section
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
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
section
def spots:Finset L:=Finset.univ.image point
theorem on_grid {W:Finset L} (inc:spots⊆W) (a:Option L→ℝ)
  (an:a none=0) (off:∀x,(¬∃i,point i=x)→ a (some x)=0):
  ∑x∈places W,a x=∑i,a (some (point i)):=by
  rw[places,Finset.sum_insert (by simp),an,zero_add,Finset.sum_image (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]
  have e:∑x∈spots,a (some x)=∑x∈W,a (some x):=by
   apply Finset.sum_subset inc
   intro x _ no
   apply off
   rintro ⟨i,rfl⟩
   exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw[←e,spots,Finset.sum_image point_inj.injOn]
end
section
def badge (D:KerD45Data) (i:I):ℕ:=if 2≤ D.k i then 1 else 0
def marks (D:KerD45Data):L→ℕ:=Function.extend point (badge D) (fun _=>0)
def badgeLow (D:KerD45Data) (T:K[X]) (i:I):ℕ:=
 if 2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0 then 1 else 0
def marksLow (D:KerD45Data) (T:K[X]):L→ℕ:=
 Function.extend point (badgeLow D T) (fun _=>0)
theorem marksLow_eq (D:KerD45Data) (T:K[X]) (i:I):
  marksLow D T (point i)=badgeLow D T i:=point_inj.extend_apply _ _ _
theorem off_marksLow (D:KerD45Data) (T:K[X]) {x:L} (no:¬∃i,point i=x):
  marksLow D T x=0:=Function.extend_apply' _ _ _ no
theorem marks_eq (D:KerD45Data) (i:I):marks D (point i)=badge D i:=point_inj.extend_apply _ _ _
theorem off_marks (D:KerD45Data) {x:L} (no:¬∃i,point i=x):marks D x=0:=
  Function.extend_apply' _ _ _ no
end
section
def token (D:KerD45Data):Option L→ℕ
 | none=>0
 | some x=>marks D x
theorem token_le (D:KerD45Data) (x:Option L):token D x≤1:=by
  cases x with
  | none=>exact Nat.zero_le _
  | some x=>
   rw[token]
   by_cases c:∃i,point i=x
   ·obtain ⟨i,rfl⟩:=c
    rw[marks_eq,badge]
    split<;> omega
   rw[off_marks D c];omega
end
end Field44
end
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
section
end
end LinearJet.Pencil.Reduced.Equiv
section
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
namespace Field44
section
variable {s:KerD45Syzygy D}
theorem det44 (t:Twin s):t.p^2+t.q*t.r≠0:=by
  rw[t.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
   (pow_ne_zero _ (loc_nonzero _))) t.cn
theorem hbez44 (t:Twin s):
  ∃v:K[X],v≠0∧∃m l:BiPoly K,C v=D.f1*m+dXBi D.f1*l:=by
  rw[nativeQuartic51]
  exact quartic_bez _ _ _ _ _ _ t.p2 t.q2 t.r2 (det44 t)
theorem hmid44 (t:Twin s):∃b:K[X],b≠0∧hasseDeriv 2 D.f1=C b:=by
  refine ⟨D.gj 1,?_,by rw[nativeQuartic51,quartic_mid]⟩
  intro z
  apply pow_ne_zero 2 t.qn
  rw[t.q2,z,mul_zero,derivative_zero]
theorem hres44 (t:Twin s) (ct:ChartNative47 D)
  {V:Finset RatK} {A a:BiPoly K} {e:ℕ}
  (j:Recovered d D.f1 D.f0 A a 1300 V) (bd:A.natDegree≤ e):
  resultant (D.f1.map μ) (A.map μ) 4 e≠0:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have hd:(D.f1.map μ).natDegree=4:=ct.hc
  have fd:(D.f0.map μ).natDegree≤5:=ct.fc
  have rn:resultant (D.f0.map μ) (D.f1.map μ) 5 4≠0:=ct.rn
  rw[natDegree_map_eq_of_injective mi] at hd fd
  rw[resultant_map_map,_root_.map_ne_zero_iff μ mi] at rn ⊢
  exact jet_res j.jet j.rel (hbez44 t) (hmid44 t) hd fd rn bd
end
section
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
section
structure Survey (D:KerD45Data) (T:K[X]) (ix b:ℕ) (dL:Hasse (FractionRing L[X]))
  (a A:BiPoly L) where
  labels:Finset K
  n:70000000≤ labels.card
  P:(↥labels)→ L[X]
  Q:(↥labels)→ L[X]
  tier:Vert (1048575+ix) (cost D) a A
  frame:Push.Frame (1048575+ix) tier.G (4*(1048575+ix)+cost D) tier.J tier.e
   a (D.f1.map μ) A P Q
  qd:∀i,(Q i).natDegree≤ b+T.natDegree
  eq:∀i,let y:=ψ (P i)/ψ (Q i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) A=(V(y) a)^2*(V(y) (D.f1.map μ))^3*dL.d2 y
  hits:∀i,hasHits D T (P i) (Q i)
  clean:∀i,SplitT (D.f1.map μ) a (μ T) (Q i)
  tn:T≠0
  ct:ChartNative47 D
  cap:∀i,D.k i≤3
end
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def W:Finset L:=spots ∪ (μ (D.gj 2)).roots.toFinset ∪ (μ T).roots.toFinset ∪ (a.coeff 0).roots.toFinset ∪
  Finset.univ.biUnion (fun i=>(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset)
theorem inc:spots⊆t.W:=by intro x h;simp[W,h]
theorem leading60:(μ (D.gj 2)).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ig:(a.coeff 0).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ih (i:↥t.labels):(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset⊆t.W:=by
  intro x h
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
include NL in
theorem raw (x:Option L) (i:↥t.labels):
  X^(3*valueG W₀ H₀ 4 h₀ t.P t.Q x i+2*varG W₀ t.tier.G a x) ∣
  X^(2*tord (μ T) x)*Push.form (chart W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x i) (dn t.Q x i):=by
  have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
  have r:=t.frame.sheet.rawVertical NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
   t.tier.low t.frame.hc t.tier.ge t.frame.fn x i
  rw[t.frame.var_eq] at r
  exact r
end
section
theorem badge_gen {ι':Type} [Fintype ι'] (k:ι'→ℕ)
  (n:Fintype.card ι'=2097152):
  let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
  let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
  ∑i:ι',(↑(if 2≤ k i then (1:ℕ) else 0):ℝ)=2097152-a-b:=by
  intro a b
  have e (i:ι'):(↑(if 2≤ k i then (1:ℕ) else 0):ℝ)=(1:ℝ)-(if k i=0 then (1:ℝ) else 0)-
     (if k i=1 then (1:ℝ) else 0):=by
   split_ifs<;> norm_num<;> omega
  simp_rw[e]
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter]
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
  change (↑(2097152:ℕ):ℝ)*1-a*1-b*1=_
  rw[show (↑(2097152:ℕ):ℝ)=2097152 by norm_num]
  ring
theorem totalToken:(∑x∈places t.W,(token D x:ℝ))=2097152-(D.n0:ℝ)-D.n1:=by
  rw[on_grid t.inc _ (by rw[token,Nat.cast_zero]) (fun x n=>by simp[token,off_marks D n])]
  simp_rw[token,marks_eq]
  unfold n0 n1
  exact badge_gen D.k BinaryIRSProfile.card_index
theorem totalG:(∑x∈places t.W,(varG W₀ t.tier.G a x:ℝ))=(t.tier.G:ℝ):=
  t.frame.totalG t.W t.ig
theorem totalA:(∑x∈places t.W,∑i,(valueG W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))=massV H₀ 4 t.Q:=
  t.frame.hSheet.totalV t.W t.ih
theorem totalRes:(∑x∈places t.W,(varRes W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)) ≤
  (t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ):=
  t.frame.totalRes t.W
theorem totalQ:(∑i,((t.Q i).natDegree:ℝ))≤
   (Fintype.card (↥t.labels):ℝ)*((b:ℝ)+T.natDegree):=by
  have e:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t.qd i
  rw[Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
  exact_mod_cast e
end
end Survey
end
end Field44
end
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401KerDOrders B6407Prefix B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem slope_zero (hd:h.natDegree≤4) (fd:f.natDegree≤5)
  (x:L) (qn:Q.eval x≠0) (hy:h.map (evalRingHom x)=0)
  (eq:V(φ P/φ Q) f=V(φ P/φ Q) h*d.d1 (φ P/φ Q)):
  (f.map (evalRingHom x)).eval (P.eval x/Q.eval x)=0:=by
  have hn:Q≠0:=by intro z;rw[z,eval_zero] at qn;contradiction
  have fqn:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
  have ye:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ fqn
  have r:form f 5 P Q*Q+form h 4 P Q*hasseDeriv 1 Q*P=
   form h 4 P Q*Q*hasseDeriv 1 P:=by
   apply IsFractionRing.injective L[X] E
   have der:=congrArg d.d1 ye
   rw[d.m1,N.map1,N.map1] at der
   simp only[map_add,map_mul,frmRat h 4 hd hn ye,frmRat f 5 fd hn ye,eq]
   linear_combination (φ Q^5*V(φ P/φ Q) h)*der-(φ Q^4*V(φ P/φ Q) h*φ (hasseDeriv 1 Q))*ye
  have hn':evalRingHom x (form h 4 P Q)=0:=by
   rw[form_map,hy];simp[form]
  have d₀:=congrArg (evalRingHom x) r
  rw[map_add,map_mul,map_mul,map_mul,map_mul,map_mul,hn',zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at d₀
  rw[form_map,form_eval _ _ _ _ (show evalRingHom x Q≠0 from qn)
     (natDegree_map_le.trans fd)] at d₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp d₀).resolve_right qn)).resolve_left (pow_ne_zero _ qn)
omit [CharP L 2] in
theorem slope_residue (x:L) (p:BiPoly L):
  (p.map (shifted x)).map (evalRingHom 0)=p.map (evalRingHom x):=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,coe_evalRingHom]
  exact (show (taylor x (p.coeff i)).eval 0= _ by rw[←coeff_zero_eq_eval_zero,taylor_coeff_zero])
theorem triple (x α:L) (p:BiPoly L) (a:OrdinaryOrder (shiftBi x α p) 3):
  (X-C α)^3∣p.map (evalRingHom x):=by
  have e:taylor α (p.map (evalRingHom x))=(shiftBi x α p).map (evalRingHom 0):=by
   rw[shiftBi,peelShift,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C,
     slope_residue,taylor_apply,add_comm]
  rw[←taylor_power_dvd,e]
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  exact a 0 i (by omega)
