import ProximityPrize.SubmissionBinaryLower.CpNative60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF

/-- At even orders a derivative cannot drop the order. Summing over the
algebraic closure forces the derivative to vanish. -/
private lemma jbM (u:G) (c:u≠0) (e:∀x:L,ord x u%2=0):
    ∃ h:G,u=h^2:=by
 apply(uh9 u).mp
 by_contra b
 let m:=∂ u/u
 have f:m≠0:=div_ne_zero b c
 have d:deg m<0:=by
  unfold m
  rw[ufz b c]
  have l:=ujh _ b
  omega
 let s:Finset L:=(ratModel m).num.roots.toFinset∪(ratModel m).denom.roots.toFinset
 have a:0≤∑ x∈s,ord x m:=by
  apply Finset.sum_nonneg
  intro x _
  unfold m
  rw[Xq x b c]
  have l:=ugV x c b
  rw[e x] at l
  omega
 rw[ujp _ _ Finset.subset_union_left Finset.subset_union_right] at a
 exact(not_lt.mpr a) d

private lemma leF {R T ν h:G} {b:ℤ}
  (m:T≠0) (p:R/T=h^2)
  (s:4*deg T≤b-2097152)
  (q:R+ν*T=0\/4*deg (R+ν*T)≤b-2097152)
  (j:∃ a:G,deg (ν+a^4)<4) (f:∂ h≠0):
  4*deg ((∂ h)^2)≤b-2097152-4*deg T:=by
 obtain⟨a,r⟩:=j
 let v:=h+a^2
 have g:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have o:v≠0:=by
  intro z;apply f;rw[←g,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have e:deg (v^2)≤max 3 ((b-2097152-4*deg T)/4):=by
  have d:v^2=(R/T+ν)+(ν+a^4):=by
   unfold v
   rw[show (h+a^2)^2=h^2+(a^2)^2 from add_pow_char_pow _ _ 2 1,
    ←pow_mul,p,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have k:=pow_ne_zero 2 o
  rw[d] at k ⊢
  refine aIF ?_ (fun _=>le_max_of_le_left (by omega)) k
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ m]]
  intro n
  have l:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz l m]
  have z:=q.resolve_left l
  omega
 have c:=ujh v (g ▸ f)
 rw[g] at c
 rw[El o] at e
 rw[El f]
 omega

def dsE (c:Tag):Bool:=match c with
 | .qa | .nr=> true
 | _=> false

def u2s (c:Tag) (b:Bool) (R T a:ℤ):Prop:=
 dsE c=true->if b then (R-T)%4=0 else R-T-(R-T)%4≤a

lemma mk7 {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (y:R≠0) (m:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ (flat:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤CQ.aea D s-2097152-4*deg T ∧
    ∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost):=by
 have n:ext R≠0:=(_root_.map_ne_zero ext).mpr y
 have k:ext T≠0:=(_root_.map_ne_zero ext).mpr m
 obtain⟨J,B⟩:=A.u2l m norm
 have zero:4*deg (1:G)≤CQ.aea D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[jO]
  rw[z];omega
 by_cases u:dsE c=true
 case neg=>
  exact⟨true,1,one_ne_zero,zero,fun _ h=>False.elim (u h)⟩
 have f (x:L):ord x (ext R/ext T)%2=0:=by
  rw[Xq x n k]
  obtain⟨_,_,_,_,_,_,_,_,_,_,g⟩:=(j.Sp x).atPlace
  have a:=g.new
  cases c <;> simp only[dsE,Bool.false_eq_true] at u
  all_goals exact a.1
 obtain⟨h,o⟩:=jbM _ (div_ne_zero n k) f
 have t:h≠0:=by
  intro z;apply div_ne_zero n k
  rw[o,z,zero_pow (by decide)]
 have b (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←Xq x n k,o,tI x t];rfl
 by_cases e:∂ h=0
 ·refine⟨true,1,one_ne_zero,zero,?_⟩
  intro x _
  change (ord x (ext R)-ord x (ext T))%4=0
  have l:=aCB t e x
  rw[b]
  omega
 have H:4*deg (ext T)≤CQ.aea D s-2097152:=by
  rwa [uec jK _ m]
 have C:ext R+ext (ji A.nu)*ext T=0 ∨
   4*deg (ext R+ext (ji A.nu)*ext T)≤CQ.aea D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+ji A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact B.resolve_left z
 have d:=leF k o H C (dgO A) e
 rw[uec jK _ m] at d
 refine⟨false,_,pow_ne_zero 2 e,d,?_⟩
 intro x _
 change ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4≤ord x ((∂ h)^2)
 rw[b,tI x e]
 have l:=ugV x t e
 omega


/-- In the nonzero logarithmic case the aIM root of R/T may itself
be a aIM.  aBU the GW QB of the derivative of its root.
If both derivatives vanish the local order differences are multiples of aaD. -/
def u0s (a b:Bool) (R T pay:ℤ):Prop:=
 if a then ((R-T)%4=0/\(if b then (R-T)%8=0 else R-T-(R-T)%8≤pay))
 else R-T-(R-T)%4≤pay



/-- The abl root controls both nonzero cases. If its GW QB
has zero differential,use the derivative of the eighth root. -/
def uwk (b c d:Bool) (R T a:ℤ):Prop:=
 u0s b c R T a ∧
 (b=true->c=true->if d then (R-T)%16=0 else R-T-(R-T)%16≤a)


