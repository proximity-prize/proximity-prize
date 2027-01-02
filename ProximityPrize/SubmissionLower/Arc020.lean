-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Scalar020
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Occupancy is nonincreasing and convex in the width of the new equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
open aae
def aFk(a w c:ℕ):= ∑g∈range (w/3+1),
 ∑k∈range ((w-3*g)/2+1), ∑j∈range (w-3*g-2*k+1),
  (a+1-(c+(1*g+k+j)))
theorem aEx(a w c d:ℕ):
  aDc a w c d=if d≤w then aFk a (w-d) c else 0:=by
 unfold aDc aFk
 by_cases hd:d≤w
 · rw[if_pos hd]
   by_cases hc:c≤a
   · rw[if_pos ⟨hc,hd⟩,azx (aBX aCj) (aBY aCj)
      (show 0<3 by decide)]
     unfold raw
     refine sum_congr rfl fun g _=>sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
     omega
   rw[if_neg (by simp[hc])]
   symm
   refine sum_eq_zero fun g _=>sum_eq_zero fun k _=>sum_eq_zero fun j _=> ?_
   omega
 simp[hd]
theorem aEy{c c':ℕ}(h:c≤c')(a w d:ℕ):
  aDc a w c' d≤aDc a w c d:=by
 rw[aEx,aEx]
 split_ifs
 · exact sum_le_sum fun _ _=>sum_le_sum fun _ _=>
    sum_le_sum fun _ _=>Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
 exact le_rfl
theorem aE1{b b':ℕ}(h:b≤b')(a w u r t z N:ℕ):
  aDE a w b' u r t z N≤aDE a w b u r t z N:=
 sum_le_sum fun j _=>aEy (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _
theorem aFi{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a:ℕ):
  ((a-c:ℕ):ℚ)≤p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ):=by
 by_cases h:c≤a
 · rw[Nat.cast_sub h,hb]
   have h₁:(a:ℚ)≤l+((a-l:ℕ):ℚ):=by
    exact_mod_cast (show a≤l+(a-l) by omega)
   have h₂:(a:ℚ)≤v+((a-v:ℕ):ℚ):=by
    exact_mod_cast (show a≤v+(a-v) by omega)
   linarith only[mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
    congrArg (fun y=>y*(a:ℚ)) hs]
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
 positivity
theorem aEw{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a w d:ℕ):
  (aDc a w c d:ℚ)≤p*aDc a w l d+q*aDc a w v d:=by
 rw[aEx,aEx,aEx]
 split_ifs
 · unfold aFk
   simp only[Nat.cast_sum]
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun g _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun k _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun j _=>aFi hp hq hs ?_ _
   simp only[Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
   linarith only[congrArg (fun y=>y*((g:ℚ)+k+j)) hs]
 simp
theorem aE0{b l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(b:ℚ)=p*l+q*v)(a w u r t z N:ℕ):
  (aDE a w b u r t z N:ℚ) ≤
   p*aDE a w l u r t z N+q*aDE a w v u r t z N:=by
 unfold aDE aDR
 simp only[Nat.cast_sum]
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun j _=>aEw hp hq hs ?_ _ _ _
 simp only[Nat.cast_add,Nat.cast_mul,hb]
 linarith only[congrArg (fun y=>y*((j+1-z:ℕ):ℚ)*r) hs]
end aaa.aeP
end
end
section
/-! The normalized costs depend affinely on the jet degree and the slope. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{v l:ℕ}{p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
theorem aEr(hh:0<h₁)(hg:0<h₂)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (eh:h=p₀*h₁+q₀*h₂):0<h:=by
 rw[eh]
 rcases hp.eq_or_lt with h₀|h₀
 · subst p₀
   simp only[zero_add] at hs
   simpa[hs] using hg
 positivity
theorem aEq(h₀:h₁≤k₁)(h₃:h₂≤k₂)
  (hp:0≤p₀)(hq:0≤q₀)
  (eh:h=p₀*h₁+q₀*h₂)(ek:k=p₀*k₁+q₀*k₂):h≤k:=by
 rw[eh,ek]
 exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)
include hs in
theorem aEp(a:ℚ):a=p₀*a+q₀*a:=by rw[←add_mul,hs,one_mul]
include hs hb he
theorem aEu(u:ℕ):
  aC5 b u s=p₀*aC5 l u s₁+q₀*aC5 v u s₂:=by
 unfold aC5
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(ajQ u:ℚ)^3*hs.symm
theorem aEv(u a w:ℕ):
  aC6 b u s a w=p₀*aC6 l u s₁ a w+q₀*aC6 v u s₂ a w:=by
 unfold aC6
 rw[hb,he]
 linear_combination 20*(ajQ u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem aFc(u:ℕ):
  aC6 b u s b u=p₀*aC6 l u s₁ l u+q₀*aC6 v u s₂ v u:=by
 unfold aC6
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(ajQ u:ℚ)^2*hs.symm
theorem aEt(u a w r t z:ℕ)(ε:ℚ):
  aC6 b u s (a+3) (w+3)+ε+z*aC6 b u s r t =
   p₀*(aC6 l u s₁ (a+3) (w+3)+ε+z*aC6 l u s₁ r t)+
   q₀*(aC6 v u s₂ (a+3) (w+3)+ε+z*aC6 v u s₂ r t):=by
 rw[aEv hs hb he,aEv hs hb he]
 linear_combination ε*hs.symm
end aaa.aeP
end
end
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure Gate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ajQ u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<aC5 b u s
 cap:aC6 b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ajQ u
 aEZ:117765*aC6 b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (aC5 b u s) (aC6 b u s b u) (aC6 b u s r t)
  (aC6 b u s (a+3) (w+3)+ε+z*aC6 b u s r t) (density f n)
  (aDe a r z L₀) m (aDE a w b u r t z a) κ σ
 size:a≤144500
namespace Gate
theorem aax(h₁:Gate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:Gate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  Gate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=aEu hs hb he u
 have hk:=aFc hs hb he u
 have hm:=aEv hs hb he u (a+3) (w+3)
 have h₀:=aEr h₁.pos h₂.pos hp hq hs hh
 refine⟨aEq h₁.first h₂.first hp hq (aEp hs _) he,
  aEq h₁.second h₂.second hp hq ?_ ?_,h₀,
  aEq h₁.cap h₂.cap hp hq hk (aEp hs _),
  aEq h₁.horizontal h₂.horizontal hp hq (aEp hs _) ?_,h₁.vertical,
  aEq h₁.aEZ h₂.aEZ hp hq ?_ (aEp hs _),
  Valid.aax h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (aEv hs hb he ..) (aEt hs hb he ..) (aE0 hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:Gate a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem aEJ{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 apply gauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:Gauge B b u l s)(ht:0≤τ)(hε:0<ε):
  aCM B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.aDD]
 exact h.aEZ
end Gate
end aaa.aeP
end
end
/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def aEj(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧Gauge B b u l s∧Gate a w b u r t z n m L₀ s f κ ε τ σ
theorem bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤251):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤251∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩
theorem aEj.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:Gate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:Gate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  aEj a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=Gate.aax h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.aEJ hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
theorem aE2(hu:3≤u)(hb:b≤251):
  ∃B:Box Coord,∃l,Gauge B b u l (ajL b u):=by
 have h₁:33*ajQ u≤ajL b u:=le_max_left ..
 have h₂:40*(b-1)≤ajL b u:=le_max_right ..
 exact gauge (l:=1) hu hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  Dp Dp (j:=ajL b u) (by simp)
end aaa.aeP
end
end
section
/-! Application of a licensed numerical interval to the full unaided layer bound. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem Gate.aEz{L₀:ℕ}(h:Gate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:Gauge B b u l s)
  (ht:aCP B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<aD7 B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.aCQ hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,aCu] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.aDD] at h₁
 exact h₂.not_ge h₁
theorem aEj.aEz(h:aEj a w b u r t z n f σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},aB3 B H b u (aDT b u) (ajQ u) l →
   ∀e:J→ℕ,(∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
    B.aeS H S y e (f/(l:ℚ)^2) (117765/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.aAQ (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).afN.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:aCP B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).adO) hsum,fun x _=>he x,hv,
   (hg.aDD _ _).le.trans ha'.cap⟩
 exact ha'.aEz hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end aaa.aeP
end
end
section
/-! Take an ordinary partial directly on the undivided auxiliary equation. This preserves contact on singular as well as regular samples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 {R:MvPolynomial Coord (Polynomial k)}{p:ℕ}
theorem aFe(h:avX Fin.val n m R):
  avX Fin.val n m (pderiv 3 R):=by
 have hs (x) (hx:x∈(pderiv 3 R).support):
   x+Finsupp.single 3 1∈R.support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv] at hx
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
 constructor
 · intro x hx
   have hd:=h.1 _ (hs _ hx)
   rw[map_add Finsupp.degree,Finsupp.degree_single] at hd
   rw[coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
   exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
    rw[Polynomial.natDegree_natCast];omega)
 intro x hx
 have h₂:=h.2 _ (hs _ hx)
 rw[map_add,map_add,Finsupp.degree_single] at h₂
 omega
theorem aFg(h:aeU k F):aeU k (pderiv 3 F):=by
 obtain⟨R,n,m,hs,hn,rfl⟩:=h
 exact⟨_,n,m,aFe hs,hn,pderiv_map⟩
theorem aEA[CharP E p](h:Prime H)(hd:pderiv 3 H≠0)
  (hj:0<j)(hp:j<p)
  (hF:¬H^(j+1)∣F)(hj':H^j∣F):
  ¬ H^j∣pderiv 3 F:=by
 obtain⟨G,rfl⟩:=hj'
 have hG:¬H∣G:=by
  intro h₀
  exact hF (by rw[pow_succ];exact mul_dvd_mul_left _ h₀)
 have h₀:(j:E)≠0:=
  fun hz=>Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
 have h₁:¬ H∣(j:MvPolynomial Coord E):=by
  intro he
  have hu:IsUnit (j:MvPolynomial Coord E):=by
   rw[←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
   exact(isUnit_iff_ne_zero.mpr h₀).map _
  exact h.not_isUnit (isUnit_of_dvd_unit he hu)
 intro hx
 rw[pderiv_mul,pderiv_pow] at hx
 have hy:=(dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
 have hz:H^(j-1)*H∣H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G):=by
  rw[←pow_succ,Nat.sub_add_cancel hj]
  convert hy using 1
  ring
 have hw:=(mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
 have hs:=(h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
 exact afh hd (Ideal.mem_span_singleton.mpr hs)
end aaa.aeP
end
end
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def aEs(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧abo Fin.val 3284 F∧aeU k F∧ ∀x∈T,F∈afE (y x) j
def aux(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧abo Fin.val 3284 F∧aeU k F∧ ∀x∈T,eval (y x) F=0
theorem aEs.lower(h:aEs k T y a (j+1) F):aEs k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>al0 _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem aEs.diff(h:aEs k T y a (j+1) F):aEs k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),aFg h.2.2.1,fun x hx=>aBG 3 (h.2.2.2 x hx)⟩
 exact acP (((abo.acJ h.1).pd _).mono (Nat.sub_le ..))
theorem aEs.extract(h:aEs k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  aux k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←afF]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (aEA hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem aCO.aEn(h:aCO T y a w a (aEs k T y a) σ)
  (hp:aB4 D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(aDE a w b u r t z a:ℚ)<σ):
  aux k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
theorem aux.subset(h:aux k T y a H)(hS:S⊆T):
  aux k S y a H:=by
 obtain⟨F,hF,h₁,h₂,h₂',h₃⟩:=h
 exact⟨F,hF,h₁,h₂,h₂',fun x hx=>h₃ x (hS hx)⟩
end aaa.aeP
end
end
section
/-! A single upper bound for both projected indices, with
room to charge the worst allowed first degree in the test. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def aFb(b u:ℚ)(s v:ℕ):=
 (aE4 s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4
theorem TypeCap.aEU
  (hc:TypeCap R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:afT k d ι n)(h₀:aeU k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)
  (hb:b₀≤y)(hdeg:y≤251)(hs:2*(y-1)≤ s)
  (hv:2*u₀-1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤aFb y u₀ s v₀:=by
 obtain⟨i,hi,ha⟩:=hc.aB7
 have hi':=hc.aCK hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 let B₀:=aox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:af0 B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 have hl:=(hc.model hR).thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
 refine hl.trans ?_
 change ((aE4 s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3≤_
 unfold mixed aFb
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 linarith only[mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (aE4 s v₀):(0:ℚ)≤_)]
end aae
end aaa
end
end
section
/-! The general setup works after extension of scalars. The physical setup retains both scales and the constant subfield. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def aES:ℚ:=43833660221348959227106596/46315
def aFf:ℚ:=16660167134212416409/46315
structure Setup(f:Family) (y:K→ Coord→E) where
 basis:f.Basis
 rate:aeQ
 afn:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:afR f ι base d y f.aaR 3 2130706433
 abd:aCO f.aaR y 144500 63000 144500 (fun _ _=>True) aES
structure Concrete(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends Setup f y where
 aj4:base=algebraMap (Polynomial k) E Polynomial.X
 properties:afT k d ι 2130706433
 supply':aCO f.aaR y 7619 3284 7619 (aEs k f.aaR y 7619) aFf
structure Incidence(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop extends TypeCap H b u where
 inside:S⊆f.aaR
 nonempty:S.Nonempty
 afN:∀z∈S,eval (y z) H=0
structure Full(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop
  extends Incidence f y H b u S where
 active:3∈H.vars
 small:b≤251
theorem Incidence.restrict(h:Incidence f y H b u T)(hS:S⊆T)(hne:S.Nonempty):
  Incidence f y H b u S:=
 ⟨h.toTypeCap,hS.trans h.inside,hne,fun z hz=>h.afN z (hS hz)⟩
theorem Concrete.afc(g:Concrete k f y)(hS:S⊆f.aaR):
  afR f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.aj4]
 exact g.jets.sub hS le_rfl
theorem Incidence.apx(h:Incidence f y H b u T)(g:Concrete k f y)
  (hpoly:ayJ k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(hb:b≤ m)(hm:m≤251)
  (hw:2*u-1<2*(m-1)):
  (T.card:ℚ)≤aFb m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)):=
 h.toTypeCap.aEU (g.afc h.inside) g.afn g.properties
  (hpoly.short hq (h.degree.le.trans (hb.trans hm)))
  h.nonempty h.afN hu h₀ hb hm le_rfl le_rfl hw
namespace Full
variable(h:Full f y H b u T)
include h
theorem restrict(hS:S⊆T)(hne:S.Nonempty):Full f y H b u S:=
 ⟨h.toIncidence.restrict hS hne,h.active,h.small⟩
theorem low:3≤u:=h.mem_index h.active
theorem derivative:pderiv 3 H≠0:=
 aoT (h.degree.le.trans_lt (h.small.trans_lt (by decide:251<2130706433))) h.active
theorem unit(g:Setup f y)(hg:Gauge B b u l s):
  B.aeS H T y (fun _=>1) (117765^2/(l:ℚ)^2) (117765/(l:ℚ)):=
 (hg.band h.toTypeCap h.active).unit g.afn Dp
  (g.jets.sub h.inside le_rfl) h.afN h.nonempty
end Full
end aaa.aeP
end
end
section
/-! Uniform cut, mandatory power, and graph estimates in the original slope. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def slice(b u a w:ℕ):ℚ:=
 (117765^2/720)*aC6 b u (ajL b u) a w
def discard(b u:ℕ):ℚ:=slice b u b u
theorem Gauge.convert(h:Gauge B b u l (ajL b u))(a w:ℕ):
  (117765^2/(l:ℚ)^2)*mixed B.a B.b b u a w=slice b u a w:=by
 rw[slice,←h.aDD,←aDN h.speed.pos]
 ring
theorem aFh(hu:3≤u)(hb:b≤251)(a w:ℕ):0≤ slice b u a w:=by
 obtain⟨B,l,hg⟩:=aE2 hu hb
 rw[slice,←hg.aDD]
 exact mul_nonneg (by positivity) (aC2 hg.toRoom ..)
namespace Full
variable(h:Full f y H b u T)
include h
theorem singular(g:Setup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤discard b u:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 exact((h.model hg.toRoom).aCb (h.unit g hg) h.derivative).trans_eq
  (hg.convert ..)
theorem intersection(g:Setup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ slice b u a w:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[←aCa hg.toStandard] at hG
 have he:=(h.model hg.toRoom).aCA (h.unit g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,hg.convert] at he
 exact he
theorem aE7(g:Setup f y)
  (hh:slice b u a w<((z:ℚ)+1)*((T.card:ℚ)-discard b u)):
  aB4 H f.aaR y a w b u z:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 apply aB4.aCt (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
 rw[hg.convert,hg.convert]
 exact hh
theorem aCm(g:Concrete k f y)(hF:aeU k H)(hu:u=v+2)
  (hs:m≤19)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:aBn m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→aBR m v≤A):
  (T.card:ℚ)≤570000000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).aCm g.properties (g.afc h.inside)
  g.afn (h.unit g.toSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end aaa.aeP
end
end
section
/-! Connection from checked width intervals to the actual size of a factor, using either one or two physical scales. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def aEk(b u r t z n:ℕ):=
 aEj 144500 63000 b u r t z n (117765^2) aES
def aFl(u:ℕ):ℕ:=
 if 15≤u∧u≤98 then max (Trace.agx (ajQ u)) 6102549800 else 7732000000
theorem aFm(u:ℕ):0<(aFl u:ℚ):=by
 unfold aFl
 split
 · unfold Trace.agx Trace.buffer
   positivity
 norm_num
def aEf(b u r t z n:ℕ):=
 aEk b u r t z n ∨
  ((aDE 7619 3284 b u r t z 7619:ℚ)<aFf ∧
   aEj 144500 63000 b u r t z n (if b≤229 then aFl u else 7732000000) aES)
theorem Incidence.coprime(h:Incidence f y H b u T)
  (hd:∀z∈T,eval (y z) D≠0):IsRelPrime D H:=by
 apply IsRelPrime.symm
 apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
 rintro ⟨G,rfl⟩
 obtain⟨z,hz⟩:=h.nonempty
 exact hd z hz (by rw[map_mul,h.afN z hz,zero_mul])
namespace Full
variable(h:Full f y H b u T)
include h
theorem plain(g:Setup f y)(hp:aB4 D f.aaR y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:aEk b u r t z n):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine aEj.aEz he g.abd hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.aCF g.afn Dp hj ho hw (by positivity)
  (hb.agv g.afn Dp hj)
theorem aEm(g:Concrete k f y)(hp:aB4 D f.aaR y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:ayJ k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:aEf b u r t z n):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.plain g.toSetup hp hd ha h₀ he
 let cost:ℚ:=if b≤229 then aFl u else 7732000000
 have hc:0<(cost:ℚ):=by
  unfold cost
  split
  · exact aFm u
  · norm_num
 have hx:=g.supply'.aEn (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine aEj.aEz he g.abd hp h.toTypeCap h.active h.derivative ha
  hc (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.afc (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.aCF g.afn Dp hj ho hw hc.le ?_
 split
 · rename_i hcap
   unfold aFl
   split
   · rename_i hu
     obtain⟨κ₀,hι⟩:=g.properties.inclusion
     have hn':=g.properties.length
     have hx':=g.afn.aay.2.2.1
     have hs':=hcap
     refine(hj.aFt (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.afn
      (by omega) g.properties.upper g.afn.af6 hb.scale hb.auB
      (hb.speed.vertical.trans hb.agE.flat.le)
      (by unfold aDT ajQ;omega) (by unfold ajQ;omega) (by unfold aDT ajQ;omega)
      hb.law hb.deg hb.aCo (by unfold aDT ajQ;omega) hb.active hcap hu.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans Dp,hfw,(by simp),hsf,hv⟩).mono ?_
     exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Trace.aEH _ _).trans (le_max_left _ _))) (by positivity)
   exact hb.solid g.afn g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
 · exact hb.solid g.afn g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end aaa.aeP
end
end
section
/-! The two degrees of a foreign prime together cost at most half of the original pair. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Factors
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
theorem aEX(ι:E →+* L)(H:MvPolynomial Coord E):
  (MvPolynomial.map ι H).totalDegree=H.totalDegree:=by
 rw[totalDegree,totalDegree,support_map_of_injective _ ι.injective]
theorem aEY(ι:E →+* L)(H:MvPolynomial Coord E):
  idx (MvPolynomial.map ι H)=idx H:=by
 unfold idx weightedTotalDegree
 rw[support_map_of_injective _ ι.injective]
theorem aE3(h:TypeCap H b u)(hp:TypeCap P n m)
  (hd:P∣ρ H)(hn:¬Prime (ρ H)):
  2*n≤b∧2*m≤u ∧
   ∃Q:MvPolynomial Coord L,TypeCap Q n m∧Q∣ρ H∧ ¬P∣Q:=by
 obtain⟨g,hg⟩:=aCr h.prime hp.prime hd hn
 have hq:Prime (twist g P):=(MulEquiv.prime_iff _).mpr hp.prime
 have ht:TypeCap (twist g P) n m:=⟨hq,
  (aEX g.toRingEquiv.toRingHom P).trans hp.degree,
  (aEY g.toRingEquiv.toRingHom P).trans hp.index⟩
 have h₀:=Covers.base hd g
 have hc:=hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
 have hr:=hc.mul_dvd hd h₀
 obtain⟨W,hw⟩:=hr
 have hl:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hw':W≠0:=right_ne_zero_of_mul (hw ▸ hl)
 have hp':=mul_ne_zero hp.prime.ne_zero hq.ne_zero
 have h₁:=(aEX (algebraMap E L) H).trans h.degree
 have h₂:=(aEY (algebraMap E L) H).trans h.index
 rw[hw,totalDegree_mul_of_isDomain hp' hw',
  totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
 rw[hw,idx,aia _ hp' hw',aia _ hp.prime.ne_zero hq.ne_zero,
  ←idx,←idx,hp.index,ht.index] at h₂
 exact⟨by omega,by omega,_,ht,h₀,hg⟩
theorem aEC(h:TypeCap H b u):
  ∃P:MvPolynomial Coord L,Prime P∧P∣ρ H:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hu:¬IsUnit (ρ H):=by
  intro hu
  exact h.degree_pos.ne' <| ((aEX (algebraMap E L) H).trans h.degree).symm.trans
   (isUnit_iff_totalDegree_of_isReduced.mp hu).2
 obtain⟨Q,hQ,hd⟩:=WfDvdMonoid.exists_irreducible_factor hu hn
 exact⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩
end aaa.Factors
end
end
section
/-! Extend the diagonal sample jets through a separable algebraic extension using the existing formally smooth lifting lemma. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Factors
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open abk.Protocol aeP
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {ι:K →+* E}{w:E}{d:Derivation ℤ E E}
def extended(L:Type)[Field L][Algebra E L](y:K→ Coord→E):=
 fun z=>aCf L (y z)
variable(L) in
theorem aEB(h:afR f ι w d y T 3 n):
  ∃D:Derivation ℤ L L,afR f ((algebraMap E L).comp ι)
   (algebraMap E L w) D (extended L y) T 3 n:=by
 have:=Algebra.FormallyEtale.of_isSeparable E L
 obtain⟨D,hD⟩:=abk.Polar.avC L d
 let j:=algebraMap E L
 refine⟨D,fun c=> ?_,?_,fun i hi=> ?_,fun a=> ?_,h.inside,?_,fun z hz=> ?_,
  fun z hz i hi=> ?_⟩
 · rw[RingHom.comp_apply,hD,h.constant,map_zero]
 · rw[hD,h.unit,map_one]
 · simpa only[map_add,map_natCast,map_one] using
    ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
 · simpa only[ak0,RingHom.comp_apply,map_sub] using
    ((map_ne_zero_iff j j.injective).mpr (h.ae6 a))
 · intro x hx z hz he
   exact h.values hx hz (j.injective he)
 · change algebraMap E L (y z 0)=_
   rw[h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
    Polynomial.map_map]
 change D (algebraMap E L (y z i))=algebraMap E L (y z _)
 rw[hD,h.aeW z hz i hi]
end aaa.Factors
end
end
section
/-! All ambient contact orders and the sum of ranks survive extension of the coefficient field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Factors
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open abk.Protocol aeP Module
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {V:Submodule E (MvPolynomial Coord E)}{j w:ℕ}
theorem aEV(x:Coord→E)(H:MvPolynomial Coord E):
  around (aCf L x) (ρ H)=ρ (around x H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add H F ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X H i ih=>rw[map_mul,map_mul,ih,map_mul,map_mul];simp[around,aCf]
theorem aEW(h:H∈afE x j):ρ H∈afE (aCf L x) j:=by
 refine aku.mpr fun i hi=> ?_
 rw[aEV,coeff_map,aku.mp h i hi,map_zero]
def aEK(L:Type)[Field L][Algebra E L](V:Submodule E (MvPolynomial Coord E)):=
 Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V:Set (MvPolynomial Coord E)))
theorem aEN(h:aCN T y b w j V):
  aCN T (extended L y) b w j (aEK L V):=by
 refine⟨Submodule.span_le.mpr ?_,fun F hF z hz=> ?_⟩
 · rintro _ ⟨G,hG,rfl⟩
   exact Extension.frame _ (h.cap hG)
 have he:aEK L V≤(afE (extended L y z) j).restrictScalars L:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨G,hG,rfl⟩
  exact aEW (h.adO _ hG z hz)
 exact he hF
theorem aEI(V:Submodule E (MvPolynomial Coord E)):
  Box.aBu ⊥ V=finrank E V:=by
 apply(Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
 intro x y h
 exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
  ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
   (sub_eq_zero.mpr h))))
theorem aEM(L:Type)[Field L][Algebra E L](h:aCN T y b w j V):
  finrank E V≤finrank L (aEK L V):=by
 let _:=Submodule.finiteDimensional_of_le h.cap
 let _:=Submodule.finiteDimensional_of_le (aEN (L:=L) h).cap
 rw[←aEI,←aEI]
 exact Extension.rank bot_le (fun F hF=>Submodule.subset_span ⟨_,hF,rfl⟩)
def aET(L:Type)[Field L][Algebra E L]{σ:ℚ}(h:aCO T y b w n (fun _ _=>True) σ):
  aCO T (extended L y) b w n (fun _ _=>True) σ where
 aDZ j:=aEK L (h.aDZ j)
 proper j hj:=aEN (h.proper j hj)
 rows _ _:=fun F _=>Submodule.subset_span (show True from trivial)
 lower:=h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=>
  aEM L (h.proper j (mem_range.mp hj))))
theorem aFd(L:Type)[Field L][Algebra E L][IsGalois E L](g:Setup f y):
  Nonempty (Setup f (extended L y)):=by
 obtain⟨D,hD⟩:=aEB L g.jets
 exact⟨g.basis,g.rate,g.afn,_,_,D,hD,aET L g.abd⟩
end aaa.Factors
end
end
/- AsterLiftPrior71 -/
section
/-! The prescribed factors survive extension of scalars. Coefficientwise linear projections commute with translation and detect ideal membership. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Factors
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Extension aeP abk.Protocol
variable{c:L}{ℓ:L →ₗ[E] E}
 {I:Ideal (MvPolynomial Coord E)}{r t z w j:ℕ}
 {y:K→ Coord→E}{T:Finset K}
theorem aE8(ℓ:L →ₗ[E] E)(c:L):
  project ℓ (MvPolynomial.C c)=MvPolynomial.C (ℓ c):=by
 ext a
 rw[ahR,coeff_C,coeff_C]
 split_ifs<;>simp
theorem aFa(ℓ:L →ₗ[E] E)(x:Coord→E)(F:MvPolynomial Coord L):
  project ℓ (around (aCf L x) F)=around x (project ℓ F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[around,aE8]
 | add F G ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X F i ih=>
  have he:MvPolynomial.X i=ρ (MvPolynomial.X i):=(map_X ..).symm
  rw[map_mul,he,aBK,map_mul (around x),aEV,aBK,ih]
theorem aE9(h:F∈afE (aCf L x) j):
  project ℓ F∈afE x j:=by
 refine aku.mpr fun i hi=> ?_
 rw[←aFa,ahR,aku.mp h i hi,map_zero]
theorem aFj(ℓ:L →ₗ[E] E)(F:MvPolynomial Coord L):
  (project ℓ F).support⊆F.support:=by
 intro i hi
 rw[mem_support_iff,ahR] at hi
 exact mem_support_iff.mpr (fun h=>hi (by rw[h,map_zero]))
theorem apx(h:∀ℓ:L →ₗ[E] E,project ℓ F∈I):F∈I.map ρ:=by
 induction F using WellFounded.induction (measure (fun g:MvPolynomial Coord L=>
  g.support.card)).wf with
 | h F ih=>
  by_cases hF:F=0
  · rw[hF];exact Ideal.zero_mem _
  obtain⟨a,ha⟩:=support_nonempty.mpr hF
  obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
  let U:=F.coeff a•ρ (project ℓ F)
  have hu:U∈I.map ρ:=
   ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
  have hs:(F-U).support⊂F.support:=by
   constructor
   · intro i hi
     by_contra hn
     apply mem_support_iff.mp hi
     unfold U
     rw[coeff_sub,coeff_smul,coeff_map,ahR,
      notMem_support_iff.mp hn]
     simp
   intro he
   apply mem_support_iff.mp (he ha)
   unfold U
   rw[coeff_sub,coeff_smul,coeff_map,ahR,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
  have hh:F-U∈I.map ρ:=by
   refine ih _ (Finset.card_lt_card hs) ?_
   intro d
   unfold U
   rw[map_sub,aBL]
   exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
  exact(sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu
theorem aEL[IsGalois E L](h:aB4 D T y b w r t z):
  aB4 (ρ D) T (extended L y) b w r t z:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
 refine⟨hn,h.degree.trans_eq (aEX _ _).symm,h.index.trans_eq
  (aEY _ _).symm,fun {j F} hF hc=> ?_⟩
 rw[←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
 apply apx
 intro ℓ
 apply Ideal.mem_span_singleton.mpr
 obtain⟨h₁,h₂⟩:=flat.azZ.mp hF
 exact h.divides (flat.azZ.mpr
  ⟨h₁.via (aFj ℓ F),h₂.via (aFj ℓ F)⟩)
  (fun x hx=>aE9 (hc x hx))
end aaa.Factors
end
end
section
/-! Transfer of the active partial and the two simultaneous equations for an irreducible factor over a separable closure. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Factors
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open aeP abk.Protocol
variable[Infinite E][Infinite L][IsSepClosed L][CharP L 2130706433][CharP E 2130706433]
 {f:Family}{y:K→ Coord→E}{T:Finset K}
theorem active(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hx:pderiv 3 H≠0):3∈P.vars:=by
 have hm:pderiv 3 (ρ H)≠0:=by
  rw[pderiv_map]
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
 by_contra hn
 have hv:=pderiv_eq_zero_of_notMem_vars hn
 apply afh hm
 apply Ideal.mem_span_singleton.mpr
 apply aB8 hH hp hd
 intro g
 obtain⟨R,hr⟩:=Covers.base hd g
 have he:pderiv 3 (twist g P)=0:=by
  rw[twist,mapEquiv_apply,pderiv_map,hv,map_zero]
 rw[hr,pderiv_mul,he,zero_mul,zero_add]
 exact dvd_mul_right ..
theorem accessible(hp:Prime P)(hd:pderiv 3 P≠0):
  Accessible (Ideal.span {P}):=by
 obtain⟨x,hx⟩:=Projection.aBU hp hd
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
  inferInstance,inferInstance,x,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap L L) P=P:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact hx
theorem full(h:Full f y H b u T)(hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b):
  Full f (extended L y) P n m T:=by
 have h₀:=h.small
 exact⟨⟨hp,h.inside,h.nonempty,fun x hx=>aCG h.prime hp.prime hd (h.afN x hx)⟩,
  active h.prime hp.prime hd h.derivative,by omega⟩
theorem aFp(h:Full f y H b u T)(g:Setup f y)
  (hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b)(hq:TypeCap Q n m)(hq':Q∣ρ H)(he:¬P∣Q):
  (T.card:ℚ)≤discard n m:=by
 obtain⟨g'⟩:=aFd L g
 exact(full h hp hd hl).intersection g' (aCi.mpr ⟨hq.degree.le,hq.index.le⟩) he
  (fun z hz=>aCG h.prime hq.prime hq' (h.afN z hz))
end aaa.Factors
end
end
section
/-! Numerical requirements on an entire test. The width limits specify exactly where a further argument may be needed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
structure aEl where
 c:ℕ
 r:ℕ
 t:ℕ
 z:ℕ
 aEO:List ℕ
deriving DecidableEq
namespace aEl
variable{W:aEl}
def agx(W:aEl)(u:ℕ):=W.c*u*1000000000000
def limit(W:aEl)(u:ℕ):=W.aEO[u-3]?.getD 0
def width(W:aEl):=251-W.r
def aEh(W:aEl)(b u:ℕ):=
 3≤u∧u≤3*b∧b+W.r≤251∧u+W.t≤109
structure aEg(W:aEl):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤109 →
  2*u-1<2*(W.width-1) ∧
  aFb W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.agx u
 aEP:∀b u,W.aEh b u→ W.limit u<b →
  aEf b u W.r W.t W.z (W.agx u)
 aEG:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109 →
  discard b u<W.agx (2*u)∨aEk b u W.r W.t W.z (W.agx (2*u))
theorem aE6(W:aEl)(hu:u≤v):W.agx u≤W.agx v:=
 Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
theorem aE5(W:aEl)(u v:ℕ):W.agx (u+v)=W.agx u+W.agx v:=by
 unfold agx
 ring
theorem aEg.positive(h:aEg W)(hu:0<u):0<W.agx u:=by
 have:=h.rate
 unfold agx
 positivity
theorem aEg.full(h:aEg W)(g:Concrete k f y)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.agx u≤T.card):
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 obtain⟨h₁,h₂⟩:=h.project u hu hw
 exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.apx g hF hm hu hn
  (show b≤W.width by unfold width;omega) (Nat.sub_le ..) h₁))
end aEl
end aaa.aeP
end
end
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
namespace aEl.aEg
variable{W:aEl}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
theorem ayS(h:W.aEg)(g:Setup f y)(hh:Full f y H b u T)
  (hp:aB4 D f.aaR y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.agx u≤T.card):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=aEC (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=aE3 hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.aE6 hu').trans hx
 rcases h.aEG _ _ hg.low ht.aCp (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (aFp hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=aFd L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,aCd]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (aEL hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.aEg)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:aB4 D f.aaR y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hx:W.agx u≤T.card):
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hf:=h.full g hF hm hh hu hb hw hx
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.ayS (L:=L) g.toSetup hf hp hd hb hw hx
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hx.not_gt (hf.aEm g hp hd ha hF hm (h.positive hu)
  (h.aEP _ _ ⟨hf.low,hh.aCp,hb,hw⟩ hn))
end aEl.aEg
end aaa.aeP
end
end
section
/-! A physical prime of positive jet degree remains prime over the rational function field. Its divisibility also contracts. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den(k:Type) [Field k]:=
 (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem aEo:Function.Injective toE:=
 MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem ajp(h:H≠0):toE H≠0:=(map_ne_zero_iff _ aEo).mpr h
theorem ahK(H:MvPolynomial Coord (Polynomial k)):
  (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem ajn(H:MvPolynomial Coord (Polynomial k)):
  (toE H).totalDegree=H.totalDegree:=by rw[totalDegree,totalDegree,ahK]
def index(H:MvPolynomial Coord (Polynomial k)):=weightedTotalDegree Fin.val H
theorem ajo(H:MvPolynomial Coord (Polynomial k)):
  idx (toE H)=index H:=by
 unfold idx index weightedTotalDegree
 rw[ahK]
theorem disjoint(h:0<H.totalDegree):
  Disjoint (den k:Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,rfl⟩ hh
 have hn:MvPolynomial.C p≠(0:MvPolynomial Coord (Polynomial k)):=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
 obtain⟨F,hF⟩:=Ideal.mem_span_singleton.mp hh
 have h':H*F≠0:=hF ▸ hn
 have he:=congrArg MvPolynomial.totalDegree hF
 rw[totalDegree_C,totalDegree_mul_of_isDomain
  (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
 omega
theorem aER(h:Prime H)(hd:0<H.totalDegree):Prime (toE H):=by
 have hp:=IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
 exact(Ideal.span_singleton_prime (ajp h.ne_zero)).mp hp
theorem aEQ(h:Prime H)(hd:0<H.totalDegree):
  toE H∣toE F↔H∣F:=by
 have hc:=IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton] at hc
 rw[←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
 rfl
end aaa.Raw
end
end
section
/-! Introduce the physical variable as an additional monomial coordinate. This makes the exact weighted physical height a weighted total degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def flip:MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k):=
 eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=>Polynomial.C (MvPolynomial.X i))
theorem aED(p:Polynomial k):
  flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
 eval₂Hom_C ..
theorem aEE(i:Coord):
  flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
   Polynomial.C (MvPolynomial.X i):=
 by rw[flip,MvPolynomial.eval₂Hom_X']
theorem aEF(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
 induction F using MvPolynomial.induction_on generalizing a with
 | C p=>
  rw[aED,Polynomial.coeff_map,coeff_C,coeff_C]
  split<;>simp
 | add F G ih ih'=>
  rw[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
 | mul_X F i ih=>
  rw[map_mul,aEE,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
  split<;>simp[ih]
def wide:MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k:=
 (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip
theorem aFr(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  (wide F).coeff (a.optionElim n)=(F.coeff a).coeff n:=by
 rw[←optionEquivLeft_coeff_coeff,←aEF]
 change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a=_
 rw[AlgEquiv.apply_symm_apply]
theorem aFs(h:F≠0):wide F≠0:=by
 intro he
 apply h
 ext a n
 rw[←aFr,he]
 simp
def weight(d:ℕ)(i:Option Coord):=i.elim 1 (fun _=>d)
theorem aFq(d n:ℕ)(a:Coord →₀ ℕ):
  Finsupp.weight (weight d) (a.optionElim n)=n+d*a.degree:=by
 rw[Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
  Finsupp.weight_eq_sum]
 simp only[weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
  Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
 exact congrArg (n+·) (sum_congr rfl (fun i _=>Nat.mul_comm ..))
end aaa.Raw
end
end
end
