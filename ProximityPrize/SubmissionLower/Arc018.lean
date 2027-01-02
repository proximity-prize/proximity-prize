-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc017
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! A prime scalar equation of two known degrees has explicit
volume and mixed costs for every box displacement. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{H:MvPolynomial Coord E}
open abk.agR
structure Model(B:Box Coord) (H:MvPolynomial Coord E) (b u:ℕ):Prop where
 agE:Room B
 prime:Prime H
 degree:weightedTotalDegree B.S H=b
 index:weightedTotalDegree B.T H=u
namespace Model
variable(h:Model B H b u)
include h
theorem frame:H∈B.frame E b u:=
 B.azZ.mpr ⟨agS.mp h.degree.le,agS.mp h.index.le⟩
theorem size(hb:b≤a)(hu:u≤w):
  (B.size (Ideal.span {H}) a w:ℚ) =
   (B.count a w:ℚ)-B.count (a-b) (w-u):=by
 have hp:=B.aAh h.prime.ne_zero h.degree h.index (a-b) (w-u)
 rw[Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hp
 rw[eq_sub_iff_add_eq]
 exact_mod_cast hp
theorem cubic(a w:ℕ):
  Cubic (fun n=>(B.size (Ideal.span {H}) (B.a*n+a) (B.b*n+w):ℚ))
   (volume B.a B.b b u/6) (mixed B.a B.b b u a w/2+part B.a B.b b u):=by
 let r:=w%6
 let t:=(w+5*u)%6
 refine⟨aBB B.a B.b a w r-aBB B.a B.b ((a:ℚ)-b) ((w:ℚ)-u) t,
  aos a w r-aos ((a:ℚ)-b) ((w:ℚ)-u) t,?_⟩
 filter_upwards [h.agE.fit w b u] with n hn
 have hb:b≤B.a*n+a:=by omega
 have hu:u≤B.b*n+w:=by omega
 have hk:6∣B.b*n:=dvd_mul_of_dvd_left h.agE.even n
 have he:(B.b*n+w)%6=r:=by
  rw[Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,zero_add,Nat.mod_mod]
 rw[h.size hb hu,count h.agE.toStandard (by omega),count h.agE.toStandard (by omega),
  he,sub_mod hk hu,Nat.cast_sub hb,Nat.cast_sub hu,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
  Nat.cast_mul]
 exact aBm B.a B.b b u a w n r t
theorem leading:coeff (B.aeX E) (Ideal.span {H}) 3=volume B.a B.b b u/6:=by
 apply(B.ray (aBt h.prime).le).eq (h.cubic 0 0).leading
 simp[Box.aBA]
theorem cost(a w:ℕ):
  Box.Mixed B (Ideal.span {H}) a w (mixed B.a B.b b u a w/2):=by
 intro n
 have hd:=(h.cubic (n*a) (n*w)).diff (h.cubic 0 0)
 have he:mixed B.a B.b b u (↑(n*a)) (↑(n*w))/2+part B.a B.b b u -
   (mixed B.a B.b b u (↑(0:ℕ)) (↑(0:ℕ))/2+part B.a B.b b u) =
    n*(mixed B.a B.b b u a w /2):=by
  unfold mixed
  push_cast
  ring
 rw[he] at hd
 exact hd.replace (by simp[Box.arh])
end Model
end aaa.aae
end
end
section
/-! A scalar model gives the count on a proper auxiliary cut,
including the singular part discarded by the linear graph. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E J:Type} [Field E]{F H:MvPolynomial Coord E}
 {T:Finset J}{x:J→ Coord→E}{A C:ℚ}
namespace Model
variable(h:Model B H b u)
include h
theorem law:Law H 3 b u:=by
 obtain⟨h₁,h₂⟩:=B.azZ.mp h.frame
 rw[h.agE.first] at h₁
 rw[h.agE.second] at h₂
 exact⟨acP h₁,h₂,fun i _=>by fin_cases i<;>decide⟩
theorem aCA(hs:B.aeS H T x (fun _=>1) A C)
  (hf:F∉Ideal.span {H})(ht:F∈B.frame E a w):
  ((T.filter (fun z=>eval (x z) F=0)).card:ℚ) ≤
   A*mixed B.a B.b b u a w:=by
 let j:J→ℕ:=fun z=>if eval (x z) F=0 then 1 else 0
 have h₀:∀z∈T,F∈Ideal.span {H}⊔afE (x z) (j z):=by
  intro z _
  apply Ideal.mem_sup_right
  unfold j
  split
  · rw[afF,aeval_eq_eval];assumption
  exact aku.mpr (fun _ h₀=>by omega)
 have hh:=hs.proper hf ht (h.cost a w) h₀
 have he:(∑z∈T,j z*1:ℕ)=(T.filter (fun z=>eval (x z) F=0)).card:=by
  simp[j,sum_boole]
 rw[he] at hh
 linarith only[hh]
theorem aCb(hs:B.aeS H T x (fun _=>1) A C)
  (hd:pderiv 3 H≠0):
  ((T.filter (fun z=>eval (x z) (pderiv 3 H)=0)).card:ℚ) ≤
   A*mixed B.a B.b b u b u:=by
 have hf:=B.azZ.mp h.frame
 exact h.aCA hs (afh hd)
  (B.azZ.mpr ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩)
end Model
end aaa.aae
end
end
section
/-! Linear scalar laws of index at most five. Graph regular samples
and add back the zeros of the denominator using the scalar surface estimate. -/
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
namespace aae.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem aCm[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.aeS R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤19)(hv:0<v₀)(hv':v₀≤3)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:aeU k R)
  (h₁:aBn s v₀≤e)
  (h₂:pderiv 2 (pderiv 3 R)≠0→3≤v₀→aBR s v₀≤e):
  (T.card:ℚ)≤570000000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=aBs hm.law hv hv' hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[afF,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.azc]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→aBR s v₀≤e:=by
  rw[G.azc] at h₂
  exact h₂
 have hg:=Graph.aBQ hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb hs (by omega) hh ha hshort h₁ hh'
 have hc:=hm.aCb hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end aae.Model
end aaa
end
end
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through eight. -/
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
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem aeQ.Valid.aCw(h:r.Valid b.d):
  ((r.c+1:ℚ)/l)*((↑(r.agK+1240:ℕ):ℚ)/l)≤(89000:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.anc
theorem aeQ.Valid.aCx(h:r.Valid b.d):
  r.wt b.d+21000000≤(r.x-18836)*(r.agK+1240):=by
 exact h.amH
theorem aeQ.Valid.aCy(h:r.Valid b.d)(hs:s≤38):
  r.wt b.d*s≤(37236*37236+2*37236)*38:=by
 have hx:=h.aay.2.2.1
 exact Nat.mul_le_mul ((Nat.sub_le _ _).trans
  (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul_left _ hx))) hs
theorem afQ.aCL{c:ℚ}(h:afQ B₀ D T j₀ s v₀ l c (r.agK+1240)):
  afQ B₀ D T j₀ s v₀ l c r.agK:=by
 refine⟨h.prime,h.dim_eq,h.agI,h.scale,h.left,h.right,h.pos,h.avr,?_⟩
 intro h'
 apply h.agd
 exact af5 h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (amq h.dim_eq.le))
theorem afQ.pole[CharP E 2130706433]
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+1240))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 3 n)
  (hm:∀z∈T,(agF d R).Regular d (j₀ z))
  (hs:af0 B₀ l s v₀)(h₁:(agF d R).Small B₀.S s)
  (h₂:(agF d R).Small B₀.T v₀)
  (hv:7≤v₀)(hs':v₀≤ s)(hmax:s≤38)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤20)
  (hsep:pderiv 3 R∉D)
  (hf:(agF d R).check d b ι u n r.x∉Ideal.span {R}):
  Invariant D T b ι u d j₀ n r B₀ l s v₀ R:=by
 let M₀:=agF d R
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18836<r.x:=by omega
 have he:=hr.aCx
 generalize hδ:(18836:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D 21000000 Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨h.aCL,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 Dp⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by unfold M₀;rw[avK];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤50300
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤50300:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 25150:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.agJ ht' (t:=1) Dp (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT 21000000) hQ (p:=2130706433) Dp
 have hd:Q.totalDegree≤(37236*37236+2*37236)*38:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  exact(acP ht').trans (hr.aCy hmax)
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤20*((37236*37236+2*37236)*38):=by
  exact_mod_cast Nat.mul_le_mul hdeg hd
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 norm_num
 linarith only[hq',hl]
end aaa
end
end
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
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
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem afR.aB9
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:100000000000000000≤T.card)
  (hq:Prime R)(hdeg:R.totalDegree≤20)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(agF d R).Small Fin.val v₀)(hv₀:0<v₀)(hmax:v₀≤11):
  (agF d R).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 intro hc
 have hp:=Ideal.isPrime_span_singleton_of_prime hq
 have hd:dim (Ideal.span {R})=3:=by
  have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  exact Nat.succ.inj hh
 have hs (z:K) (hz:z∈T):j₀ z∈zeroLocus E (Ideal.span {R}):=by
  intro F hF
  rw[aeval_eq_eval]
  exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
 have hm (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (h.aeW z hz).agj (hv z hz) (ha z hz)
 have ht':Tangent ((agF d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[avK];exact Ideal.zero_mem _)
 have hn:=hb.length
 have hx:=hr.aay.2.2.1
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.assemble rfl hm hr (by omega) hp (by omega) hs ht'
  (by rw[agH,sub_self];exact Ideal.zero_mem _) hc
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ e
  exact agw fun i=>e i (g.orbit.lower i)
 have hG:R∈RingHom.ker φ:=he ▸ Ideal.mem_span_singleton_self R
 have hd':dim (RingHom.ker φ)=3:=he ▸ hd
 have hg:=g.covered (afd E) hbase h rfl hm hseen (by rwa[←he]) hx (by omega)
 let L:=(affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hl:0<L:=leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hu:=g.agG (m:=2) hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
  hW (fun i hi=>by omega) hv₀ hG hR (awX hG hR hq.ne_zero) hd'
  (e:=2*L) (by change L<2*L;linarith)
  (a:=15000000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 have hu':=hg.mass (RingHom.ker_isPrime φ) hd' Dp
  (fun z hz=>⟨0,apC (by rw[←he];exact hs z hz) hG (ha z hz)⟩) hu
  (b:=30000000000000*(v₀:ℚ)^2*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hu'
 have hh:=apS (by simp) hs hu'
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 have ht'':(100000000000000000:ℚ)≤T.card:=by exact_mod_cast ht
 have hm':(v₀:ℚ)^2*R.totalDegree≤11^2*20:=by
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg
 rw[←he'] at hm'
 norm_num[Nat.factorial] at hh
 linarith only[ht'',hh,hm']
end aaa
end
end
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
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
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem afR.aCz[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:100000000000000000≤T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ l s v₀)(hl:l≤49584)(h3:3∣l)
  (hdeg:Law R 3 b₀ w₀)(hi:3∈R.vars)(hmax:b₀≤20)
  (hb₀:2*(b₀-1)≤ s)(hw₀:2*(w₀-3)+1≤v₀)
  (hv₀:7≤v₀)(hv':v₀≤11)(hs':v₀≤ s)(hmax':s≤38):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (89000^2/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hf:=h.aB9 hb hr ht hq (hdeg.agv.trans hmax) hR hv ha
  (hdeg.second (d:=d) hw₀) hs.index hv'
 have h₁:(agF d R).Small B₀.S s:=
  by rw[hs.first];exact hdeg.first hs.agv hb₀
 have h₂:(agF d R).Small B₀.T v₀:=
  by rw[hs.second];exact hdeg.second hw₀
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcurve:=h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
 refine aeR.mono ?_ hr.aCw
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+1240):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   (hcurve.restrict hD).sub hu,hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hI:=hH.pole hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs' hmax'
  hD' hq (hdeg.agv.trans hmax) hsep hf
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
end aaa
end
end
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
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
structure aB3(B:Box Coord) (R:MvPolynomial Coord E) (b u s v l:ℕ):Prop extends
  Model B R b u where
 active:3∈R.vars
 small:b≤251
 speed:af0 B l s v
 scale:l≤49584
 auB:3∣l
 deg:2*(b-1)≤ s
 aCo:2*(u-3)+1≤v
namespace aB3
variable(h:aB3 B₀ R b₀ u₀ s v₀ l)
include h
theorem derivative:pderiv 3 R≠0:=
 aoT (h.law.agv.trans_lt
  (show b₀<2130706433 by have:=h.small;omega)) h.active
theorem curve(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 (117765/(l:ℚ)):=by
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 refine(hj.curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
  h.aCo hr (by omega) (by omega)).mono ?_
 exact div_le_div_of_nonneg_right (by exact_mod_cast hr.aay.2.2.2.2.1) (by positivity)
theorem aCF(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n)
  (ho:∀z∈T,R∈afE (j₀ z) (w₀ z))(hw:0 < ∑z∈T,w₀ z)
  (ha:0≤a₀)
  (hh:aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (a₀/(l:ℚ)^2)):
  B₀.aeS R T j₀ w₀ (a₀/(l:ℚ)^2) (117765/(l:ℚ)):=
 ⟨h.prime,h.agE.toStandard,ho,hw,hh,h.curve hr hn hj,by positivity,by positivity⟩
theorem agv(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (117765^2/(l:ℚ)^2):=by
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 exact(hj.agK h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.aCo
  hr (by omega) (by omega)).mono (by rw[div_pow])
end aB3
end aae
end aaa
end
end
section
/-! Project away the last coordinate by evaluating it at zero.
A linear cut recovers exactly the three-coordinate mixed cost. -/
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
omit [Infinite E] [CharP E 2130706433] in
theorem aCl(hj:afR f ι u d j₀ T 3 n)(i:Coord):
  afR f ι u d (an8 i ∘ j₀) T i n:=by
 have h₀ (z:K):(an8 i ∘ j₀) z 0=j₀ z 0:=by
  simp[an8]
 refine⟨hj.constant,hj.unit,hj.char,hj.ae6,hj.inside,?_,?_,?_⟩
 · simpa only[h₀] using hj.values
 · intro z hz
   rw[h₀,hj.init _ hz]
 intro z hz j hj'
 simp only[Function.comp_apply,an8,ite_eq_left hj'.le,
  ite_eq_left (show(⟨j.val+1,by omega⟩:Coord)≤ i from hj')]
 exact hj.aeW _ hz _ (hj'.trans_le (by fin_cases i<;>decide))
omit [Infinite E] [CharP E 2130706433] in
theorem aCv(hp:Prime R)(hr:pderiv 3 R=0):
  MvPolynomial.X 3∉Ideal.span {R}:=by
 intro h
 obtain⟨F,he⟩:=Ideal.mem_span_singleton.mp h
 have h₀:=congrArg (pderiv 3) he
 rw[pderiv_X_self,pderiv_mul,hr,zero_mul,zero_add] at h₀
 exact hp.not_unit (isUnit_of_dvd_one ⟨_,h₀⟩)
theorem Model.apx
  (hm:Model B₀ R b₀ u₀)
  (hj:afR f ι u d j₀ T 3 n)
  (hr:r.Valid b.d)(hn:1074472≤n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤251):
  (T.card:ℚ)≤(117765/6)^2*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have h₀:=aCl hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hc:=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.aeS R T (an8 i₀ ∘ j₀) (fun _=>1)
   ((117765/6)^2) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.agE.toStandard,?_,?_,?_,?_,by norm_num,by positivity⟩
  · intro z hz
    rw[afF,aeval_eq_eval,Function.comp_apply,aoh (aca.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · simpa only[Nat.cast_ofNat] using h₀.agK hl hvar hchar hs hb hw hr (by omega) (by omega)
  simpa only[Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.azZ,hs.first,hs.second]
  exact⟨abo.var _,abo.var _⟩
 have hh:=hm.aCA hscene (aCv hm.prime (ha.silent hi)) hf
 simpa[an8,hi.not_ge] using hh
end aae
end aaa
end
end
section
/-! Normalization of a prime scalar law, valid for every
admissible choice of the two caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{H:MvPolynomial Coord E}
open abk.agR
def idx(H:MvPolynomial Coord E):=weightedTotalDegree Fin.val H
theorem aCu(H:MvPolynomial Coord E):
  weightedTotalDegree (fun _=>1) H=H.totalDegree:=
 le_antisymm (agS.mpr (abo.acJ le_rfl))
  (acP (agZ _ _))
theorem aCn(H:MvPolynomial Coord E):idx H≤3*H.totalDegree:=by
 apply agS.mpr
 intro z hz
 have he:=le_totalDegree hz
 change z.degree≤H.totalDegree at he
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum] at he
 rw[Finsupp.weight_eq_sum]
 refine(sum_le_sum (g:=fun j=>3*(z j•(1:ℕ))) (fun j _=> ?_)).trans ?_
 · simp only[smul_eq_mul,mul_one,mul_comm 3]
   exact Nat.mul_le_mul_left _ (show j.val≤3 by omega)
 rw[←mul_sum]
 exact Nat.mul_le_mul_left _ he
structure TypeCap(H:MvPolynomial Coord E) (b u:ℕ):Prop where
 prime:Prime H
 degree:H.totalDegree=b
 index:idx H=u
namespace TypeCap
variable(h:TypeCap H b u)
include h
theorem aB7:∃i∈H.vars,active H i:=by
 have hn:=apa (Ideal.isPrime_span_singleton_of_prime h.prime).ne_top
  (Ideal.mem_span_singleton_self H) h.prime.ne_zero
 exact⟨_,max'_mem _ hn,fun _ hi=>le_max' _ _ hi⟩
theorem aCp:u≤3*b:=by rw[←h.degree,←h.index];exact aCn H
theorem degree_pos:0<b:=by
 obtain⟨i,hi,_⟩:=h.aB7
 obtain⟨x,hx,hx'⟩:=an0 hi
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=le_totalDegree hx
 change Finsupp.degree (y+Finsupp.single i 1)≤H.totalDegree at he
 rw[map_add,Finsupp.degree_single,h.degree] at he
 omega
theorem mem_index{j:Coord}(hj:j∈H.vars):j.val≤u:=by
 obtain⟨x,hx,hx'⟩:=an0 hj
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=(agZ Fin.val H) _ hx
 rw[map_add,Finsupp.weight_single,one_smul,←idx,h.index] at he
 omega
theorem model(hB:Room B):Model B H b u:=
 ⟨hB,h.prime,by rw[hB.first,aCu,h.degree],by rw[hB.second];exact h.index⟩
theorem aCK(hu:0<u){i:Coord}(hi:active H i):0< i.val:=by
 by_contra hh
 have he:abo Fin.val 0 H:=by
  intro z hz
  rw[Finsupp.weight_eq_sum]
  exact(sum_eq_zero fun j _=>by
   by_cases h₀:z j=0
   · simp[h₀]
   have hj:=hi j ((mem_vars_iff_mem_support j).mpr ⟨z,hz,Finsupp.mem_support_iff.mpr h₀⟩)
   rw[show j.val=0 by omega,smul_zero]).le
 exact hu.not_ge (h.index.symm.trans_le (agS.mpr he))
theorem single {J : Type} {T : Finset J} {x : J → Coord → E}
    (hu : u = 0) (hi : Set.InjOn (fun z => x z 0) (T : Set J))
    (he : ∀ z ∈ T,eval (x z) H = 0) : T.card ≤ b := by
  refine (apL (i:=0) (fun j hj => ?_) h.prime.ne_zero hi he).trans_eq h.degree
  have := h.mem_index hj
  exact Fin.ext (show j.val=0 by omega)
end TypeCap
end aaa.aae
end
end
section
/-! Coefficient transport, descent of fixed elements and normalized divisors over a Galois extension. -/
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
def twist(g:Aut):=MvPolynomial.mapEquiv Coord g.toRingEquiv
theorem aCH(g:Aut)(H:MvPolynomial Coord E):twist g (ρ H)=ρ H:=by
 ext a
 unfold twist
 rw[mapEquiv_apply,coeff_map,coeff_map]
 exact g.commutes _
theorem aCI(g h:Aut)(P:MvPolynomial Coord L):
  twist g (twist h P)=twist (h.trans g) P:=by
 ext a
 simp only[twist,mapEquiv_apply,coeff_map]
 rfl
theorem aCJ(P:MvPolynomial Coord L):twist (AlgEquiv.refl:Aut) P=P:=by
 ext a
 rw[twist,mapEquiv_apply,coeff_map]
 rfl
theorem fixed(h:∀g:Aut,twist g P=P):
  ∃R:MvPolynomial Coord E,ρ R=P:=by
 rw[←Set.mem_range,mem_range_map_iff_coeffs_subset]
 intro c hc
 obtain⟨i,_,rfl⟩:=mem_coeffs_iff.mp hc
 apply(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=E) (P.coeff i)).mpr
 intro g
 have ht:=congrArg (fun F:MvPolynomial Coord L=>F.coeff i) (h g)
 simp only[twist,mapEquiv_apply,coeff_map] at ht
 exact ht
theorem normalize(hn:P≠0):
  ∃Q:MvPolynomial Coord L,Associated P Q∧ ∃a,Q.coeff a=1:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hn
 have he:=mem_support_iff.mp ha
 have hu:=(isUnit_iff_ne_zero.mpr (inv_ne_zero he)).map (MvPolynomial.C (σ:=Coord))
 exact⟨P*MvPolynomial.C (P.coeff a)⁻¹,⟨hu.unit,rfl⟩,a,by
  rw[mul_comm,coeff_C_mul,inv_mul_cancel₀ he]⟩
theorem aCs(hp:P.coeff a=1)(hq:Q.coeff a=1)
  (h:Associated P Q):P=Q:=by
 obtain⟨v,rfl⟩:=h
 obtain⟨c,_,hc⟩:=isUnit_iff_eq_C_of_isReduced.mp v.isUnit
 rw[hc,mul_comm,coeff_C_mul,hp,mul_one] at hq
 rw[hc,hq,map_one,mul_one]
theorem aCh(hp:P.coeff a=1)(h:∀g:Aut,Associated P (twist g P)):
  ∃R:MvPolynomial Coord E,ρ R=P:=by
 apply fixed
 intro g
 refine(aCs hp ?_ (h g)).symm
 rw[twist,mapEquiv_apply,coeff_map,hp,map_one]
end aaa.Factors
end
end
section
/-! Descend the least common multiple of the conjugates. Its existence follows by minimizing total degree, without an orbit enumeration. -/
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
def Covers(E:Type)[Field E][Algebra E L](P F:MvPolynomial Coord L):=
 ∀g:L ≃ₐ[E] L,twist g P∣F
theorem Covers.base(h:P∣ρ H):Covers E P (ρ H):=by
 intro g
 simpa only[aCH] using map_dvd (twist g) h
theorem Covers.move(h:Covers E P F)(g:Aut):Covers E P (twist g F):=by
 intro t
 have hh:=map_dvd (twist g) (h (t.trans g.symm))
 rw[aCI,show(t.trans g.symm).trans g=t by ext x;simp] at hh
 exact hh
theorem Covers.left(h:Covers E P F):P∣F:=by
 simpa only[aCJ] using h (AlgEquiv.refl:Aut)
theorem aCc(h:F∣G)(hn:G≠0)(he:G.totalDegree≤F.totalDegree):
  Associated F G:=by
 obtain⟨R,rfl⟩:=h
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
 have ht:=totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree=0 by omega)
 have h₀:R.coeff 0≠0:=by
  intro hx
  rw[hx,map_zero] at ht
  exact hn (by rw[ht,mul_zero])
 have hu:=isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr h₀,ht⟩
 exact⟨hu.unit,rfl⟩
theorem Covers.minimal(h:Covers E P F)(hf:F≠0):
  ∃Q:MvPolynomial Coord L,Q≠0∧Covers E P Q ∧
   ∀G,Covers E P G→Q∣G:=by
 letI:GCDMonoid (MvPolynomial Coord L):=UniqueFactorizationMonoid.toGCDMonoid _
 let W (n:ℕ):= ∃Q:MvPolynomial Coord L,Q≠0∧Covers E P Q∧Q.totalDegree=n
 have hx:∃n,W n:=⟨_,F,hf,h,rfl⟩
 obtain⟨Q,hQ,hc,hd⟩:=Nat.find_spec hx
 refine⟨Q,hQ,hc,fun G hg=> ?_⟩
 have hu:=gcd_dvd_left Q G
 have hv:=gcd_dvd_right Q G
 have hn:=ne_zero_of_dvd_ne_zero hQ hu
 have hw:Covers E P (gcd Q G):=fun g=>dvd_gcd (hc g) (hg g)
 have hz:Q.totalDegree≤(gcd Q G).totalDegree:=hd.le.trans
  (Nat.find_min' hx ⟨_,hn,hw,rfl⟩)
 exact(aCc hu hQ hz).dvd'.trans hv
theorem Covers.descend(h:Covers E P F)(hf:F≠0):
  ∃R:MvPolynomial Coord E,Covers E P (ρ R) ∧
   ∀G,Covers E P G→ρ R∣G:=by
 obtain⟨Q,hQ,hc,hv⟩:=h.minimal hf
 obtain⟨M,hm,a,ha⟩:=normalize hQ
 have hm':Covers E P M:=fun g=>(hc g).trans hm.dvd
 have hs (G) (hg:Covers E P G):M∣G:=hm.dvd'.trans (hv G hg)
 have hh (g:Aut):Associated M (twist g M):=by
  refine associated_of_dvd_dvd (hs _ (hm'.move g)) ?_
  have hh:=map_dvd (twist g) (hs _ (hm'.move g.symm))
  rwa[aCI,show g.symm.trans g=(AlgEquiv.refl:Aut) by ext x;simp,aCJ] at hh
 obtain⟨R,rfl⟩:=aCh ha hh
 exact⟨R,hm',hs⟩
end aaa.Factors
end
end
section
/-! A base prime is the least common multiple of the conjugates of any one of its factors. Every factor lies in that same orbit. -/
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
theorem aCC(h:ρ D∣ρ H):D∣H:=by
 by_cases hd:D=0
 · rw[hd,map_zero,zero_dvd_iff] at h
   have h₀:=(map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mp h
   exact h₀.symm ▸ dvd_zero _
 obtain⟨Q,hq⟩:=h
 have hn:ρ D≠0:=
  (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
 have ht (g:Aut):twist g Q=Q:=by
  have he:=congrArg (twist g) hq
  rw[aCH,map_mul,aCH,hq] at he
  exact(mul_left_cancel₀ hn he).symm
 obtain⟨R,rfl⟩:=fixed ht
 rw[←map_mul] at hq
 exact⟨R,MvPolynomial.map_injective _ (algebraMap E L).injective hq⟩
theorem aB8(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hf:Covers E P F):ρ H∣F:=by
 have hn:=(map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  hH.ne_zero
 obtain⟨R,hc,hm⟩:=(Covers.base hd).descend hn
 have hu:¬ IsUnit R:=fun hh=>hp.not_isUnit (isUnit_of_dvd_unit hc.left (hh.map ρ))
 have hd':=aCC (hm _ (Covers.base hd))
 have he:=(hH.irreducible.dvd_iff.mp hd').resolve_left hu
 exact(map_dvd ρ he.dvd).trans (hm _ hf)
theorem transitive(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hq:Prime Q)(hq':Q∣ρ H):∃g:Aut,Associated (twist g P) Q:=by
 obtain⟨R,hr⟩:=hq'
 have hn:=(map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  hH.ne_zero
 have hR:R≠0:=right_ne_zero_of_mul (hr ▸ hn)
 by_contra! ht
 have hc:Covers E P R:=by
  intro g
  have hg:Prime (twist g P):=(MulEquiv.prime_iff _).mpr hp
  have hh:=Covers.base hd g
  rw[hr] at hh
  exact(hg.dvd_or_dvd hh).resolve_left (fun h'=>ht g (hg.associated_of_dvd hq h'))
 have hl:=aB8 hH hp hd hc
 obtain⟨W,hw⟩:=hl
 rw[hr,mul_comm Q,mul_assoc] at hw
 exact hq.not_isUnit (isUnit_of_dvd_one ⟨W,mul_left_cancel₀ hR ((mul_one R).trans hw)⟩)
theorem aCr(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)(hn:¬Prime (ρ H)):
  ∃g:Aut,¬ P∣twist g P:=by
 by_contra! ht
 have hc:Covers E P P:=fun g=>
  (hp.associated_of_dvd ((MulEquiv.prime_iff _).mpr hp) (ht g)).dvd'
 exact hn ((associated_of_dvd_dvd hd (aB8 hH hp hd hc)).prime hp)
end aaa.Factors
end
end
section
/-! All factors of a base prime contain every base-rational sample of the prime. -/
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
theorem aCB{x:Coord→ L}(h:F≠0)(he:eval x F=0):
  ∃Q:MvPolynomial Coord L,Prime Q∧Q∣F∧eval x Q=0:=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (h rfl)
 | h₂ a ha=>exact False.elim ((ha.map (eval x)).ne_zero he)
 | h₃ a p ha hp ih=>
  rw[map_mul] at he
  rcases mul_eq_zero.mp he with he|he
  · exact⟨p,hp,dvd_mul_right ..,he⟩
  obtain⟨Q,hQ,hd,hx⟩:=ih ha he
  exact⟨Q,hQ,hd.trans (dvd_mul_left ..),hx⟩
def aCf(L:Type)[Field L][Algebra E L](x:Coord→E):=algebraMap E L ∘ x
theorem aCd(x:Coord→E)(H:MvPolynomial Coord E):
  eval (aCf L x) (ρ H)=algebraMap E L (eval x H):=
 (map_eval _ _ _).symm
theorem aCe(g:Aut)(x:Coord→E)(P:MvPolynomial Coord L):
  eval (aCf L x) (twist g P)=g (eval (aCf L x) P):=by
 have he:g.toRingEquiv.toRingHom ∘ aCf L x=aCf L x:=
  funext (fun i=>g.commutes _)
 have h:=map_eval g.toRingEquiv.toRingHom (aCf L x) P
 rw[he] at h
 exact h.symm
theorem aCG(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)(hx:eval x H=0):
  eval (aCf L x) P=0:=by
 have hn:=(map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  hH.ne_zero
 obtain⟨Q,hQ,hq,hx'⟩:=aCB hn (show eval (aCf L x) (ρ H)=0
  by rw[aCd,hx,map_zero])
 obtain⟨g,hg⟩:=transitive hH hp hd hQ hq
 have hz:=map_dvd (eval (aCf L x)) hg.dvd'
 rw[hx',zero_dvd_iff,aCe] at hz
 exact(map_eq_zero_iff g g.injective).mp hz
end aaa.Factors
end
end
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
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
namespace aB3
variable(h:aB3 B₀ R b₀ u₀ s v₀ l)
include h
theorem solid(hr:r.Valid b.d)
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hR:ayJ k m R)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧aeU k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7732000000/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hp.inclusion
 have hn:=hp.length
 have hx:=hr.aay.2.2.1
 exact hj.solid h.speed hι hp.deriv hp.char hr
  (by omega) hp.upper h.scale h.auB (h.speed.vertical.trans h.agE.flat.le)
  h.law h.deg h.aCo h.active h.small h.prime hR hm haux
theorem pole(hr:r.Valid b.d)
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (ht:100000000000000000≤T.card)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hb:b₀≤20)(hv₀:7≤v₀)(hv':v₀≤11)(hs:v₀≤ s)(hs':s≤38):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (89000^2/(l:ℚ)^2):=by
 exact hj.aCz hp hr ht h.prime hR hv ha h.speed
  h.scale h.auB h.law h.active hb h.deg h.aCo hv₀ hv' hs hs'
theorem unit(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)(ht:T.Nonempty):
  B₀.aeS R T j₀ (fun _=>1) (117765^2/(l:ℚ)^2) (117765/(l:ℚ)):=by
 apply h.aCF hr hn hj _ _ (by norm_num) (h.agv hr hn hj)
 · intro z hz
   rw[afF,aeval_eq_eval]
   exact hv z hz
 simpa using card_pos.mpr ht
end aB3
end aae
end aaa
end
end
section
/-! Exact ambient multiplicities and the effect of division
on the order of a section at each sample. -/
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
def Exact(x:Coord→E)(F:MvPolynomial Coord E)(n:ℕ):=
 ∃a,aAA (around x F) a∧a.degree=n
namespace Exact
theorem aAQ(x:Coord→E)(hf:F≠0):∃n,Exact x F n:=by
 obtain⟨a,ha⟩:=aAA.aAQ (aAD x hf)
 exact⟨_,a,ha,rfl⟩
theorem adO(h:Exact x F n):F∈afE x n:=by
 obtain⟨a,ha,rfl⟩:=h
 exact ha.afE
theorem upper(h:Exact x F n):n≤F.totalDegree:=by
 obtain⟨a,ha,rfl⟩:=h
 exact(le_totalDegree (mem_support_iff.mpr ha.nonzero)).trans (amk ..)
theorem order(h:Exact x F n):F∈afE x m↔m≤n:=by
 constructor
 · obtain⟨a,ha,rfl⟩:=h
   exact fun hh=>le_of_not_gt (fun he=>ha.nonzero (aku.mp hh _ he))
 exact fun he=>al0 x he h.adO
theorem afN(h:Exact x F n):eval x F=0↔0<n:=by
 rw[←aeval_eq_eval,←afF,h.order]
 rfl
theorem absent(hx:eval x F≠0):Exact x F 0:=by
 obtain⟨n,hn⟩:=aAQ x (show F≠0 by rintro rfl;exact hx (map_zero _))
 exact Nat.eq_zero_of_not_pos (mt hn.afN.mpr hx) ▸ hn
theorem regular(hf:eval x F=0)(hd:eval x (pderiv 3 F)≠0):Exact x F 1:=by
 obtain⟨n,hn⟩:=aAQ x (show F≠0 by rintro rfl;exact hd (by rw[map_zero,map_zero]))
 have hpos:=hn.afN.mp hf
 have hlt:¬2≤n:=by
  intro he
  apply hd
  rw[←aeval_eq_eval,←afF]
  exact aBG 3 (hn.order.mpr he)
 rwa[show 1=n by omega]
theorem mul(hf:Exact x F m)(hg:Exact x G n):Exact x (F*G) (m+n):=by
 obtain⟨a,ha,rfl⟩:=hf
 obtain⟨b,hb,rfl⟩:=hg
 exact⟨_,by rw[map_mul];exact ha.mul hb,map_add Finsupp.degree a b⟩
theorem pow(h:Exact x F m)(i:ℕ):Exact x (F^i) (i*m):=by
 induction i with
 | zero=>
  rw[pow_zero,zero_mul]
  exact absent (by rw[map_one];exact one_ne_zero)
 | succ i ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul h
theorem divide(h:Exact x F m)(hG:F*G∈afE x n):G∈afE x (n-m):=by
 by_cases hg:G=0
 · rw[hg];exact Ideal.zero_mem _
 obtain⟨a,ha⟩:=aAQ x hg
 have he:=(h.mul ha).order.mp hG
 exact ha.order.mpr (by omega)
end Exact
end aaa.aeP
end
end
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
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
theorem aCk(hf:F*G∈B.frame E a w)(hn:F≠0)(hn':G≠0):
  weightedTotalDegree B.S F≤a∧weightedTotalDegree B.T F≤w ∧
  G∈B.frame E (a-weightedTotalDegree B.S F) (w-weightedTotalDegree B.T F):=by
 obtain⟨h₁,h₂⟩:=B.azZ.mp hf
 rw[←agS,aia _ hn hn'] at h₁ h₂
 exact⟨by omega,by omega,B.azZ.mpr ⟨agS.mp (by omega),agS.mp (by omega)⟩⟩
theorem aCg(hf:F*G∈B.frame E a w)(hn:F≠0):
  G∈B.frame E a w:=by
 by_cases he:G=0
 · rw[he];exact Submodule.zero_mem _
 exact B.azR (Nat.sub_le _ _) (Nat.sub_le _ _) (aCk hf hn he).2.2
def regular(H:MvPolynomial Coord E)(T:Finset J)(y:J→ Coord→E):=
 T.filter fun z=>eval (y z) (pderiv 3 H)≠0
theorem aCE(hm:Model B H b u)(hh:B.aeS H T y (fun _=>1) A C)
  (hd:pderiv 3 H≠0):
  (T.card:ℚ)-A*mixed B.a B.b b u b u≤(regular H T y).card:=by
 have h₀:=hm.aCb hh hd
 have hx:=card_filter_add_card_filter_not (s:=T) (fun z=>eval (y z) (pderiv 3 H)=0)
 change _+(regular H T y).card=_ at hx
 rw[←hx,Nat.cast_add]
 linarith only[h₀]
theorem aCD(hm:Model B H b u)(hh:B.aeS H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(regular H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈regular H T y,F∈afE (y x) j)(hz:z<j):
  H∣F:=by
 by_contra hn
 let v:=fun x=>if eval (y x) (pderiv 3 H)≠0 then j else 0
 have hc (x) (hx:x∈T):F∈Ideal.span {H}⊔afE (y x) (v x):=by
  apply Ideal.mem_sup_right
  unfold v
  split
  · rename_i he
    exact ho _ (mem_filter.mpr ⟨hx,he⟩)
  exact aku.mpr (fun _ h=>by omega)
 have h₀:=hh.proper (fun h=>hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
 have he:(∑x∈T,v x*1:ℕ)=j*(regular H T y).card:=by
  simp only[v,mul_one,←sum_filter,sum_const,smul_eq_mul]
  exact mul_comm _ _
 rw[he,Nat.cast_mul] at h₀
 have hi:((z:ℚ)+1)*(regular H T y).card≤j*(regular H T y).card:=by
  exact_mod_cast Nat.mul_le_mul_right _ hz
 linarith only[hl,h₀,hi]
theorem aCq(hm:Model B H b u)(hh:B.aeS H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(regular H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈regular H T y,F∈afE (y x) j):
  H^(j-z)∣F:=by
 induction j generalizing F with
 | zero=>simp
 | succ j ih=>
  by_cases hz:z<j+1
  · obtain⟨G,rfl⟩:=aCD hm hh hl hf ho hz
    rw[show j+1-z=j-z+1 by omega,pow_succ']
    apply mul_dvd_mul_left
    apply ih (aCg hf hm.prime.ne_zero)
    intro x hx
    obtain⟨hx₀,hx₁⟩:=mem_filter.mp hx
    have he:=hh.orders x hx₀
    rw[afF,aeval_eq_eval] at he
    exact(Exact.regular he hx₁).divide (ho x hx)
  rw[Nat.sub_eq_zero_of_le (by omega:j+1≤z),pow_zero]
  exact one_dvd _
end aaa.aeP
end
end
/- AsterPrior71 -/
section
/-! Requirements on a product removed from every section.
Both the empty product and two prescribed primes are allowed. -/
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
def flat:=aox 6 1 Dp Dp
theorem aCj:flat.Standard:=standard _ _
theorem aCa(h:B.Standard)(a w:ℕ):B.frame E a w=flat.frame E a w:=by
 ext F
 rw[B.azZ,flat.azZ,h.first,h.second,aCj.first,aCj.second]
theorem aCi:F∈flat.frame E a w↔F.totalDegree≤a∧idx F≤w:=by
 rw[flat.azZ,aCj.first,aCj.second,←agS,←agS,aCu,idx]
structure aB4(D:MvPolynomial Coord E) (T:Finset J) (y:J→ Coord→E)
  (a w r t z:ℕ):Prop where
 ne:D≠0
 degree:r≤D.totalDegree
 index:t≤ idx D
 divides:∀{j F},F∈flat.frame E a w→(∀x∈T,F∈afE (y x) j)→D^(j-z)∣F
namespace aB4
theorem none(T:Finset J)(y:J→ Coord→E)(a w z:ℕ):
  aB4 1 T y a w 0 0 z:=
 ⟨one_ne_zero,by omega,by omega,fun _ _=>by simp⟩
theorem narrow(h:aB4 D T y a w r t z){a' w' r' t' z':ℕ}
  (ha:a'≤a)(hw:w'≤w)(hr:r'≤r)(ht:t'≤t)(hz:z≤z'):
  aB4 D T y a' w' r' t' z':=by
 refine⟨h.ne,hr.trans h.degree,ht.trans h.index,fun {j F} hF he=> ?_⟩
 exact(pow_dvd_pow _ (Nat.sub_le_sub_left hz j)).trans
  (h.divides (flat.azR ha hw hF) he)
theorem two(h:aB4 D T y a w r t z){r' t':ℕ}
  (h':aB4 G T y a w r' t' z)(hc:IsRelPrime D G):
  aB4 (D*G) T y a w (r+r') (t+t') z:=by
 refine⟨mul_ne_zero h.ne h'.ne,?_,?_,?_⟩
 · rw[totalDegree_mul_of_isDomain h.ne h'.ne]
   exact Nat.add_le_add h.degree h'.degree
 · rw[idx,aia _ h.ne h'.ne]
   exact Nat.add_le_add h.index h'.index
 intro j F hF he
 rw[mul_pow]
 exact hc.pow.mul_dvd (h.divides hF he) (h'.divides hF he)
theorem aCt(hm:Model B H b u)(hh:B.aeS H S y (fun _=>1) A C)
  (hd:pderiv 3 H≠0)(hs:S⊆T)
  (hl:A*mixed B.a B.b b u a w <
   ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u)):
  aB4 H T y a w b u z:=by
 have hb:=hm.degree
 have hu:=hm.index
 rw[hm.agE.first,aCu] at hb
 rw[hm.agE.second] at hu
 refine⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho=> ?_⟩
 rw[←aCa hm.agE.toStandard] at hF
 exact aCq hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
  (aCE hm hh hd) (by positivity))) hF (fun x hx=>ho x (hs (mem_filter.mp hx).1))
end aB4
end aaa.aeP
end
end
end
