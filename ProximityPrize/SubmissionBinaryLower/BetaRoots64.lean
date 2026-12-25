import ProximityPrize.SubmissionBinaryLower.BetaExterior63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
def root3 (z t:ℤ):ℤ:=(root2 z t+t)/2
def root4 (z t:ℤ):ℤ:=(root3 z t+t)/2
def floor64 (z t:ℤ):ℤ:=min (-(root3 z t%2)) (-(root4 z t%2))
def LocalFee64 (z t b φ:ℤ):Prop:=
 fee64 z t b≤φ ∧
 (z≤ -2→2≤t→(if 0≤t+z then -z else (t-z)/2-1)≤φ)
def LastZero64 (z t:ℤ) (allow:Prop):Prop:=
 z%2=0 ∧ (t+z<0→(t+z)%4=0) ∧ (3≤t→3≤t+z→allow)
structure Tail64 (z t b φ:ℤ) (allow:Prop):Prop where
 parity:z<0→z%2=0
 step:LocalFee64 z t b φ ∨
  (LastZero64 z t allow ∧ ((t+z)/2<0→((t+z)/2)%2=0) ∧
  (LocalFee64 ((t+z)/2) t b φ ∨ (LastZero64 ((t+z)/2) t allow ∧ φ=0)))
def credit64 (k:ℕ) (a ρ τ:ℤ):Prop:=
 ¬(2≤a∧((k=1∧8*a+20*ρ-8*τ= -8)∨(k=2∧8*a+20*ρ-8*τ=0)))
structure Deep64 (k:ℕ) (a ρ τ y t φ:ℤ):Prop where
 base:floor64 (a+y+ρ-2*τ) t≤φ
 tail:8≤τ→Tail64 (root3 (a+y+ρ-2*τ) t) t (levelBudget64 a ρ τ y t) φ (credit64 k a ρ τ)

variable {A T V W J:G} {z t b:ℤ} {x:L}

/- The last two roots can be chosen once for the whole finite sum.
   The logarithmic derivative always uses the first nonsquare root. -/
structure Extension64 (D:Tape A T) where
 last:D.j=4
 rootFour:G
 rootFive:G
 sq:rootFour^2=T*D.U
 nextSq:∂ rootFour=0→ rootFive^2=T*rootFour
variable {D₁:Tape A T}
theorem extend64 (D:Tape A T) (h:D.j=4):Nonempty (Extension64 D):=by
 obtain ⟨rootFour,hz⟩:=(rational_derivative_eq_zero_iff_square (T*D.U)).mp (by
  rw[rationalDerivative_mul,D.sz (by omega),D.uz h.ge,zero_mul,mul_zero,add_zero])
 by_cases z:∂ rootFour=0
 ·obtain ⟨rootFive,hy⟩:=(rational_derivative_eq_zero_iff_square (T*rootFour)).mp (by
   rw[rationalDerivative_mul,D.sz (by omega),z,zero_mul,mul_zero,add_zero])
  exact ⟨⟨h,rootFour,rootFive,hz.symm,fun _=>hy.symm⟩⟩
 exact ⟨⟨h,rootFour,0,hz.symm,fun e=>False.elim (z e)⟩⟩
noncomputable def Extension64.fee (P:Extension64 D₁) (x:L):ℤ:=
 if ∂ P.rootFour=0 then (if ∂ P.rootFive=0 then 0 else ord x (∂ P.rootFive/P.rootFive)) else ord x (∂ P.rootFour/P.rootFour)
theorem Extension64.total (P:Extension64 D₁) (s:Finset L)
 (good:∀ x∉s,0≤P.fee x):(∑ x∈s,P.fee x)≤0:=by
 by_cases hz:∂ P.rootFour=0
 ·by_cases hy:∂ P.rootFive=0
  ·simp [fee,hz,hy]
  simp only[fee,ite_eq_left hz,ite_eq_right hy] at good ⊢
  exact fee_sum64 _ hy _ good
 simp only[fee,ite_eq_right hz] at good ⊢
 exact fee_sum64 _ hz _ good
theorem Extension64.lower (P:Extension64 D₁) (h:At x A z) (p:At x T t):
 floor64 z t≤P.fee x:=by
 have hu:=P.last
 have r:At x D₁.R ((z+t)/2):=by
  have f:At x (D₁.R^2) (t+z):=by rw[D₁.rr (by omega)];exact p.prod h
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by omega⟩
 have u:At x D₁.U (root2 z t):=by
  have f:At x (D₁.U^2) (t+(z+t)/2):=by rw[D₁.uu (by omega)];exact p.prod r
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by unfold root2 root1;omega⟩
 have v:At x P.rootFour (root3 z t):=by
  have f:At x (P.rootFour^2) (t+root2 z t):=by rw[P.sq];exact p.prod u
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by unfold root3;omega⟩
 unfold floor64 fee
 split_ifs with hz hy
 ·omega
 ·have f:At x (P.rootFive^2) (t+root3 z t):=by rw[P.nextSq hz];exact p.prod v
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  have eq:ord x P.rootFive=root4 z t:=by unfold root4;omega
  apply le_trans (min_le_right ..)
  rw[←eq]
  exact terminal_log_lower _ n hy
 apply le_trans (min_le_left ..)
 rw[←v.2]
 exact terminal_log_lower _ v.1 hz

private theorem price64 (C:Test x A T V W J z t b) (d:∂ A≠0):
 LocalFee64 z t b (ord x (∂ A/A)):=
 ⟨C.logA d,C.last d⟩
private theorem noDer64 {allow:Prop} (C:Test x A T V W J z t b)
 (d:∂ A=0) (mark:3≤b→Ge x (∂ V) 1→allow) (small:b<3→allow):
 LastZero64 z t allow:=by
 refine ⟨C.af.even (Or.inl d),C.par d,?_⟩
 intro a e
 by_cases c:3≤b
 ·exact mark c (C.mark d (by omega) c)
 exact small (by omega)
theorem Extension64.tail {allow:Prop} (P:Extension64 D₁) (C:Test x A T V W J z t b)
 (mark:3≤b→Ge x (∂ V) 1→allow) (small:b<3→allow):
 Tail64 (root3 z t) t b (P.fee x) allow:=by
 have j:=P.last
 have f:=D₁.fl C.af C.tf
 have r:Test x D₁.R T (V+A) (W+D₁.R) J (root1 z t) t b:=
  C.shift (D₁.az (by omega)) (D₁.rr (by omega)) (by
   have a:=f.az (by omega);have s:=f.sz (by omega);unfold root1;omega)
 have u:Test x D₁.U T (V+A+D₁.R) (W+D₁.R+D₁.U) J (root2 z t) t b:=
  r.shift (D₁.rz (by omega)) (D₁.uu (by omega)) (by
   have a:=f.rz (by omega);have s:=f.sz (by omega);unfold root2 root1;omega)
 have v:Test x P.rootFour T (V+A+D₁.R+D₁.U) (W+D₁.R+D₁.U+P.rootFour) J (root3 z t) t b:=
  u.shift (D₁.uz (by omega)) P.sq (by
   have a:=f.uz (by omega);have s:=f.sz (by omega);unfold root3 root2 root1;omega)
 have az:∂ (V+A+D₁.R+D₁.U)=∂ V:=by
  rw[rationalDerivative_add,rationalDerivative_add,rationalDerivative_add,D₁.az (by omega),
    D₁.rz (by omega),D₁.uz (by omega),add_zero,add_zero,add_zero]
 refine ⟨v.parity.1,?_⟩
 by_cases zd:∂ P.rootFour=0
 ·have e:=v.af.even (Or.inl zd)
  have w:=v.shift zd (P.nextSq zd) (i:=(t+root3 z t)/2) (by have s:=f.sz (by omega);omega)
  refine Or.inr ⟨noDer64 v zd (by rw[az];exact mark) small,w.parity.1,?_⟩
  by_cases yd:∂ P.rootFive=0
  ·right
   exact ⟨noDer64 w yd (by rw[rationalDerivative_add,zd,add_zero,az];exact mark) small,
    by simp [fee,zd,yd]⟩
  left;simp only [fee,ite_eq_left zd,ite_eq_right yd]
  exact price64 w yd
 left;simp only [fee,ite_eq_right zd]
 exact price64 v zd
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
theorem floor_shift64 {n:ℤ}:
 floor64 (z-96*n) (t-64*n)=floor64 z t:=by
 unfold floor64 root4 root3 root2 root1
 omega
theorem deepFloor (F:NativeRootLevel d) (hf:4≤F.j) (c:g^4=Ndom.coeff 1)
 (qn:q≠0) {D₂:Lab d g} (P:Extension64 D₂) (x:L):
 floor64 (zz (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x))
 (tt (po q x) (tauOrder d x) (sourceOrder d x))≤P.fee x:=by
 have div:16∣2^F.j:=pow_dvd_pow 2 hf
 have k:po d.e x=((2:ℕ)^F.j:ℤ)*((F.e0.map jK).rootMultiplicity x:ℤ):=by
  have u:=(po_at x _ d.e_ne).2
  rw[F.denominator,pol,map_pow,map_pow] at u
  rw[F.denominator,←u]
  exact ((po_at x _ F.e_nonzero).power _).2
 obtain ⟨v,hv⟩:=div
 let n:ℤ:=(v:ℤ)*(F.e0.map jK).rootMultiplicity x
 have hn:po d.e x=16*n:=by
  rw[k,←Nat.cast_pow,hv,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
 have ha:At x (pol (D.gj 2)) (leadingOrder D x):=po_at _ _ D.g2_ne_zero
 have hs:At x (pol d.source) (sourceOrder d x):=po_at _ _ (sn d)
 have hd:At x (pol d.d) (tauOrder d x):=po_at _ _ d.d_ne
 have he:=(po_at x _ d.e_ne).scale hn
 rw[←floor_shift64 (n:=n)]
 exact P.lower ((((ha.prod hs).prod (ra d x)).quot (((he.power 3).prod hd).power 2)).scale
   (by unfold zz;omega))
  (((hs.prod (po_at x _ qn)).quot ((((ga x c).prod (he.power 2)).prod
   (hd.power 2)).power 2)).scale (by unfold tt;omega))

theorem Extension64.site {a H ρ τ y θ i m φ:ℤ} {k l:ℕ}
 (P:Extension64 D₁) (s:Site k l a H ρ τ y (tt θ τ y) φ i m)
 (base:floor64 (zz a ρ τ y) (tt θ τ y)≤P.fee x)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (contact:Contact64 x V a H ρ τ y)
 (prim:k=2→2≤a→1≤H→Ge x (∂ V) 1→False):
 Deep64 k a ρ τ y (tt θ τ y) (P.fee x):=by
 refine ⟨base,?_⟩
 intro big
 have ha:=s.ha
 have cap:=s.kind
 have it:=s.intt
 have low:k≤1→ -1≤H:=s.low
 have high:=s.mid
 have yn:k≤3→y=1:=fun e=>(s.node e).trans (ite_eq_left (by omega))
 have yo:k=4→y=0:=fun e=>(s.out e).2.1 (by omega)
 have d:-12≤8*a+20*ρ-8*τ:=by
  interval_cases k
  ·exact (s.z rfl).1
  ·have:=(s.o rfl).1;omega
  ·have:=(s.d rfl).1;omega
  ·have:=(s.tri rfl).1;omega
  have:=(s.out rfl).2.2.1;omega
 have C:=(R (by omega)).test64 ha (by omega) big (by omega) d (by omega)
 apply P.tail C
 ·intro _ e
  rintro ⟨h,⟨one,hard⟩|⟨two,hard⟩⟩
  ·have hy:=yn (by omega)
   have hh:=((s.o one).2.2.1 hard).2
   have lim:=(contact big (by omega) (by omega) (by omega) 1 e).2 le_rfl
   omega
  have hh:=(s.d two).2.2.1 hard
  exact prim two h (by have:=hh.1 (by omega);omega) e
 intro small
 rintro ⟨h,hw⟩
 unfold levelBudget64 tt at small
 unfold tt at it
 rcases hw with ⟨eq,hard⟩|⟨eq,hard⟩ <;>have hy:=yn (by omega)<;>omega

end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
