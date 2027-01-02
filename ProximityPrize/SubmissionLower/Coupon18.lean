import ProximityPrize.SubmissionLower.SiftJet18
import ProximityPrize.SubmissionLower.Arc037
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through ten. The rank bound only needs a
strict upper estimate for the leading coefficient. We take eleven
tenths of that coefficient to keep the ambient bound uniform. -/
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
/-- A surface rate is valid if the tangent test fits in the reserve assigned to it. -/
structure a4I(r:aeQ) (d b s agx extra steps:ℕ):Prop where
 upper:(r.c+1)*(r.agK+extra)≤agx^2
 agE:r.wt d+steps≤(r.x-18836)*(r.agK+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*((37236*37236+2*37236)*s)≤ steps*83000
def a4K(b s:ℕ):=if b≤10∧s≤18 then 88051 else if b≤11∧s≤20 then 88077 else if b≤12∧s≤22 then 88106 else if b≤13∧s≤24 then 88138 else if b≤14∧s≤26 then 88172 else if b≤15∧s≤28 then 88209 else if b≤18∧s≤34 then 88335 else if b≤25∧s≤48 then 88758 else if b≤28∧s≤54 then 88998 else if b≤29∧s≤56 then 89092 else if b≤30∧s≤58 then 89197 else if b≤31∧s≤60 then 89306 else if b≤32∧s≤62 then 89418 else if b≤33∧s≤64 then 89534 else if b≤34∧s≤66 then 89652 else if b≤35∧s≤68 then 89775 else if b≤36∧s≤70 then 89901 else if b≤37∧s≤72 then 90031 else if b≤38∧s≤74 then 90163 else 90299
theorem a4L(b s:ℕ):88051≤a4K b s:=by
 unfold a4K
 by_cases h:b≤10∧s≤18
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤11∧s≤20
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤12∧s≤22
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤13∧s≤24
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤14∧s≤26
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤15∧s≤28
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤18∧s≤34
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤25∧s≤48
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤28∧s≤54
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤29∧s≤56
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤30∧s≤58
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤31∧s≤60
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤32∧s≤62
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤33∧s≤64
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤34∧s≤66
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤35∧s≤68
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤36∧s≤70
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤37∧s≤72
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤38∧s≤74
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 decide
theorem a4P(hr:r.Valid b.d)(hb:b₀≤39)(hs:s≤76):
  ∃extra steps,a4I r b.d b₀ s (a4K b₀ s) extra steps:=by
 have hc:=hr.aay.2.2.2.2.1
 have hp:=hr.af7.2.2.1
 have hc_tight:=hr.anE
  -- Interpolate the zero surcharge and the reserved 21 million steps.
 unfold a4K
 by_cases h:b₀≤10∧s≤18
 · rw[if_pos h]
   refine⟨178,3007072,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤11∧s≤20
 · rw[if_pos h]
   refine⟨218,3675310,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤12∧s≤22
 · rw[if_pos h]
   refine⟨261,4410372,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤13∧s≤24
 · rw[if_pos h]
   refine⟨308,5212258,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤14∧s≤26
 · rw[if_pos h]
   refine⟨360,6080968,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤15∧s≤28
 · rw[if_pos h]
   refine⟨415,7016501,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤18∧s≤34
 · rw[if_pos h]
   refine⟨604,10224044,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.af7.1
     rw[Nat.mul_comm r.agK] at h₁
     have h₂:=hr.amH
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤25∧s≤48
 · rw[if_pos h]
   refine⟨1240,21000000,?_,hr.amH,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤28∧s≤54
 · rw[if_pos h]
   refine⟨1602,25400000,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤29∧s≤56
 · rw[if_pos h]
   refine⟨1744,27130470,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤30∧s≤58
 · rw[if_pos h]
   refine⟨1903,29068360,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤31∧s≤60
 · rw[if_pos h]
   refine⟨2068,31073075,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤32∧s≤62
 · rw[if_pos h]
   refine⟨2238,33144613,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤33∧s≤64
 · rw[if_pos h]
   refine⟨2414,35282975,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤34∧s≤66
 · rw[if_pos h]
   refine⟨2595,37488161,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤35∧s≤68
 · rw[if_pos h]
   refine⟨2782,39760171,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤36∧s≤70
 · rw[if_pos h]
   refine⟨2974,42099004,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤37∧s≤72
 · rw[if_pos h]
   refine⟨3172,44504662,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤38∧s≤74
 · rw[if_pos h]
   refine⟨3375,46977143,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.amH
     have h₂:=hr.aay.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 refine⟨3583,49516448,?_,?_,by decide,by decide,?_⟩
 · rw[Nat.mul_add]
   omega
 · have h₁:=hr.amH
   have h₂:=hr.aay.2.1
   rw[Nat.mul_add] at h₁ ⊢
   omega
 · exact(Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans Dp
theorem a4O(hr:r.Valid b.d)(hb:b₀≤28)(hs:s≤54):
  ∃extra steps,a4I r b.d b₀ s (a4K b₀ s) extra steps:=
 a4P hr (hb.trans Dp) (hs.trans Dp)
variable{steps extra agx:ℕ}
theorem a4I.ags(h:a4I r b.d b₀ s agx extra steps):
  ((r.c+1:ℚ)/l)*((↑(r.agK+extra:ℕ):ℚ)/l)≤(agx:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
theorem afQ.agN{c:ℚ}(h:afQ B₀ D T j₀ s v₀ l c (r.agK+extra)):
  afQ B₀ D T j₀ s v₀ l c r.agK:=by
 refine⟨h.prime,h.dim_eq,h.agI,h.scale,h.left,h.right,h.pos,h.avr,?_⟩
 intro h'
 apply h.agd
 exact af5 h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (amq h.dim_eq.le))
theorem afQ.a4M[CharP E 2130706433]
  (spec:a4I r b.d b₀ s agx extra steps)
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 3 n)
  (hm:∀z∈T,(agF d R).Regular d (j₀ z))
  (hs:af0 B₀ l s v₀)(h₁:(agF d R).Small B₀.S s)
  (h₂:(agF d R).Small B₀.T v₀)
  (hv:7≤v₀)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤39)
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
 have he:=spec.agE
 generalize hδ:(18836:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D steps Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨h.agN,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by unfold M₀;rw[avK];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤83000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤83000:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 41500:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.agJ ht' (t:=1) Dp (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.aay.2.2.1
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(acP ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*83000:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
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
theorem afR.a4J
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:13700000000000*v₀^2*R.totalDegree<T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(agF d R).Small Fin.val v₀)(hv₀:0<v₀):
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
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.assemble rfl hm hr (by omega) hp ht₀ hs ht'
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
  (e:=11*L/10) (by change L<11*L/10;linarith)
  (a:=7700000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 have hu':=hg.mass (RingHom.ker_isPrime φ) hd' Dp
  (fun z hz=>⟨0,apC (by rw[←he];exact hs z hz) hG (ha z hz)⟩) hu
  (b:=13700000000000*(v₀:ℚ)^2*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hu'
 have hh:=apS (by simp) hs hu'
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 norm_num[Nat.factorial] at hh
 have hh':(T.card:ℚ)≤13700000000000*(v₀:ℚ)^2*R.totalDegree:=by
  rw[←he']
  convert hh using 1<;>ring
 exact(not_lt_of_ge hh') (by exact_mod_cast ht)
theorem afR.af3
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card∧(v₀≤7∨90000000000000000≤T.card))
  (hq:Prime R)(hdeg:R.totalDegree≤28)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(agF d R).Small Fin.val v₀)(hv₀:0<v₀)
  (hmax:v₀≤15∨v₀≤17∧R.totalDegree≤21∨v₀≤19∧R.totalDegree≤15):
  (agF d R).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 refine h.a4J hb hr (by have:=ht.1;omega) ?_ hq hR hv ha hW hv₀
 rcases ht with ⟨ht,hv₇|ht'⟩
 · rw[Nat.mul_assoc]
   exact(Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hv₇ 2) hdeg)).trans_lt
    (lt_of_lt_of_le (by decide:13700000000000*(7^2*28)<60000000000000000) ht)
 have hbnd:v₀^2*R.totalDegree≤6300:=by
  rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans Dp
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans Dp
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans Dp
 rw[Nat.mul_assoc]
 exact(Nat.mul_le_mul_left _ hbnd).trans_lt
  (lt_of_lt_of_le (by decide:13700000000000*6300<90000000000000000) ht')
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
theorem afR.a4N[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:13700000000000*v₀^2*b₀<T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ l s v₀)(hl:l≤49584)(h3:3∣l)
  (hdeg:Law R 3 b₀ w₀)(hi:3∈R.vars)(hmax:b₀≤39)
  (hb₀:2*(b₀-1)≤ s)(hw₀:2*(w₀-3)+1≤v₀)
  (hv₀:7≤v₀)(hs':v₀≤ s)(hmax':s≤76):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((a4K b₀ s:ℚ)^2/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have ht':=(Nat.mul_le_mul_left (13700000000000*v₀^2) hdeg.agv).trans_lt ht
 have hf:=h.a4J hb hr ht₀ ht' hq hR hv ha (hdeg.second (d:=d) hw₀) hs.index
 have h₁:(agF d R).Small B₀.S s:=
  by rw[hs.first];exact hdeg.first hs.agv hb₀
 have h₂:(agF d R).Small B₀.T v₀:=
  by rw[hs.second];exact hdeg.second hw₀
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcurve:=h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
 obtain⟨extra,steps,spec⟩:=a4P hr hmax hmax'
 refine aeR.mono ?_ spec.ags
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   (hcurve.restrict hD).sub hu,hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hI:=hH.a4M spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs'
  hD' hq hdeg.agv hmax hsep hf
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
namespace aB3
variable(h:aB3 B₀ R b₀ u₀ s v₀ l)
include h
theorem a4M(hr:r.Valid b.d)
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (ht₀:1<T.card)(ht:13700000000000*v₀^2*b₀<T.card)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hb:b₀≤39)(hv₀:7≤v₀)(hs:v₀≤ s)(hs':s≤76):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((a4K b₀ s:ℚ)^2/(l:ℚ)^2):=by
 exact hj.a4N hp hr ht₀ ht h.prime hR hv ha h.speed
  h.scale h.auB h.law h.active hb h.deg h.aCo hv₀ hs hs'
end aB3
end aae
end aaa
end
end
end
section
noncomputable section
namespace aaa.bgm
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwf(a w z r:ℕ):=(adI.entries a w z).filter (fun x=>aab.tail x<r)
def fwg(E:Type)[Field E](a w z r:ℕ):=
 restrictSupport E (↑(fwf a w z r):Set Shape)
theorem afB:x∈fwf a w z r↔x.degree≤a∧ord x≤w∧x 3≤z∧aab.tail x<r:=by
 rw[fwf,mem_filter,entry,ad8]
 omega
theorem afD:F∈fwg E a w z r↔ ∀x∈F.support,x∈fwf a w z r:=
 mem_restrictSupport_iff E
theorem fwl(a w z:ℕ):Monotone (fwg E a w z):=by
 intro r s hrs F hF
 refine afD.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,ht⟩:=afB.mp (afD.mp hF x hx)
 exact afB.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩
theorem fwj(hn:F≠0):F∈fwg E a w z r↔
  F.totalDegree≤a∧idx F≤w∧bgp F≤z∧width F<r:=by
 rw[afD]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(afB.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(afB.mp (h x hx)).2.1,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(aem x).le.trans (afB.mp (h x hx)).2.2.1
   rw[width,weightedTotalDegree,hg]
   exact(afB.mp (h x hx)).2.2.2
 rintro ⟨ha,hw,hz,hr⟩ x hx
 exact afB.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (aem x).symm.le.trans ((agZ tag F _ hx).trans hz),
  (agZ scale F _ hx).trans_lt hr⟩
instance fwi:Module.Finite E (fwg E a w z r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem fwo(E:Type)[Field E](a w z r:ℕ):
  finrank E (fwg E a w z r)=(fwf a w z r).card:=by
 rw[fwg,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end
section
set_option backward.isDefEq.respectTransparency false
section
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwb(H:MvPolynomial Coord E)(a w z r:ℕ):=
 fwg E (a-H.totalDegree) (w-idx H) (z-2) (r-width H)
def fwh(φ:MvPolynomial Coord E →ₐ[E] L)(a w z r:ℕ):=
 (fwg E a w z r).map φ.toLinearMap
instance fwp:Module.Finite E (fwh φ a w z r):=by
 unfold fwh
 infer_instance
theorem fwm(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgp H=2)(hz:2≤z):
  H*F∈fwg E a w z r↔F∈fwb H a w z r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[fwj (mul_ne_zero hh he),fwb,fwj he,totalDegree_mul_of_isDomain hh he,
  idx,width,bgp,aia _ hh he,aia _ hh he,aia _ hh he]
 simp only[idx,width,bgp] at ht hu ⊢
 omega
theorem fwk(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgp H=2)(hz:2≤z)
  (r:ℕ):fwg E a w z r⊓LinearMap.ker φ.toLinearMap =
   (fwb H a w z r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈fwg E a w z r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(fwm hh hb hu ht hz).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(fwm hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩
theorem fwn(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgp H=2)(hz:2≤z)
  (r:ℕ):finrank E (fwh φ a w z r)+(fwf (a-H.totalDegree) (w-idx H) (z-2) (r-width H)).card =
   (fwf a w z r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (fwg E a w z r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,fwk hp hh hb hu ht hz,ahM _ hx,
  fwb,fwo,fwo] at hg
 exact hg
end
section
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwc(a w z q t:ℕ):=(adI.entries a w z).filter (fun x=>aab.tail x+q=t)
theorem fwe(a w z q t:ℕ):
  (fwf a w z (t+1-q)).card=(fwf a w z (t-q)).card+(fwc a w z q t).card:=by
 have he:fwf a w z (t+1-q)=fwf a w z (t-q) ∪ fwc a w z q t:=by
  ext x
  by_cases hx:x∈adI.entries a w z<;>simp[fwc,fwf,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem fwq(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  Monotone (fwh φ a w z):=
 fun _ _ hrs=>Submodule.map_mono (fwl a w z hrs)
theorem fwr(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  fwh φ a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((fwj he).mp hF).2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def aaQ(a w z b u q t:ℕ):=(fwc a w z 0 t).card-(fwc (a-b) (w-u) (z-2) q t).card
theorem bil(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:bgp H=2)(hz:2≤z)(t:ℕ):
  finrank E (fwh φ a w z (t+1))=finrank E (fwh φ a w z t)+
   aaQ a w z H.totalDegree (idx H) (width H) t ∧
  (fwc (a-H.totalDegree) (w-idx H) (z-2) (width H) t).card≤(fwc a w z 0 t).card:=by
 have hm:=Submodule.finrank_mono (fwq φ a w z (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=fwn hp hh hb hu ht hz t
 have h₂:=fwn hp hh hb hu ht hz (t+1)
 have he:=fwe a w z 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[fwe,he] at h₂
 unfold aaQ
 omega
def afr(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z t:ℕ):=
 aab.ahN l (fwh φ a w z t)
theorem biv(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):
  Monotone (afr φ l a w z):=fun _ _ ht=>afg le_rfl (fwq φ a w z ht)
theorem biw(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):afr φ l a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afr,fwr] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance bis:Module.Finite E (afr φ l a w z t):=ahP
theorem biu(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:bgp H=2)(hz:2≤z)(l t:ℕ):
  finrank E (afr φ l a w z (t+1))=finrank E (afr φ l a w z t)+
   (l+1)*aaQ a w z H.totalDegree (idx H) (width H) t:=by
 rw[afr,afr,ahO,ahO,(bil hp hh hb hu ht hz t).1,mul_add]
end
end
section
open aaa.adI aaa.aab MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
theorem bhY(H:ahI k):bgp (toE H)=bgp H:=by
 unfold bgp weightedTotalDegree
 rw[ahK]
theorem bik(ht:bgp H=2)(hu:Raw.index H=6):
  aab.width (toE H)=6:=by
 have hv:aab.width (toE H)≤6:=(ahg _).trans ((Raw.ajo _).le.trans hu.le)
 apply le_antisymm hv
 have he:bgp (toE H)=2:=(bhY H).trans ht
 by_contra! hw
 have hu':bgp (toE H)≤1:=by
  refine Finset.sup_le fun x hx=> ?_
  rw[aem]
  have hh:aab.tail x≤aab.width (toE H):=agZ scale _ x hx
  rw[aen] at hh
  omega
 omega
theorem bir(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈fwa k l a w z):
  aab.project k φ P∈afr φ l a w z (w+1):=by
 obtain⟨hd,hf⟩:=fv8.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply afD.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,hz⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact afB.mpr ⟨ha,hw,hz,by rw[aen];rw[ad8] at hw;omega⟩
theorem bix(φ:MvPolynomial Coord E →ₐ[E] L):
  afr φ l a w z t≤afq φ l a w t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine afC.mpr fun x hx=> ?_
 obtain⟨hd,hw,_,ht⟩:=afB.mp (afD.mp hF _ hx)
 exact afA.mpr ⟨hd,hw,ht⟩
structure bgn(b u L h l a w z m e δ c:ℕ):Prop where
 ajs:bim b u a w z m e δ
 aaS:ajh a w z
 small:ajh (a-b) (w-u) (z-2)
 aaR:a≤l
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z b u (ajr (131071+h) L m e) h δ c <
  bip l a w z b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem fv9(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgp H=2)
  (hp:∀P∈fwa k l a w z,π P∈fwa k l a w z)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:bgn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z m e δ c)
  (ht: ∑t∈range (w+1),
   aaQ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l a w (t+1)∧y≠0:=by
 have hh':=bmT.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgp H≤2 from ⟨le_rfl,le_rfl,hZ.le⟩)
 have h₁:=bgo hh hD hM.aaS hM.small hM.aaR hh' hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((bhY H).trans hZ) hM.ajs.cap l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) hZ bgw
  (biw φ l a w z) (biv φ l a w z)
  (fun _=>bis) (fun t _=>hr t)
  (fun P hP=>bir φ (afg le_rfl aGw (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,bix φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end
end
end aaa.bgm
end
end
section
section
/-! Choose the tile and exact rates for the four terminal indices. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
def vertical(u:ℕ):=if u=5 then 3 else 2*u-5
def horizontal(b u:ℕ):=
 if u=5 then b-1 else if u=7∧(b=7∨b=8) then 2*(b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def radius(u:ℕ):=if u=5 then 2 else 1
def aaN(u:ℕ):=if u=5 then 1 else 2
def rate(b u:ℕ):=if u=5 then 117765 else a4K b (horizontal b u)
def aaI(u:ℕ):ℕ:=if u=6 then 60000000000 else 90000000000
theorem aay(h:core b u₁):
  2≤b∧b≤39∧5≤u₁∧u₁≤12 ∧
  0<vertical u₁∧vertical u₁<horizontal b u₁ ∧
  b-1≤horizontal b u₁∧u₁-3+1≤vertical u₁∧horizontal b u₁≤76 ∧
  (u₁≠5→2*(b-1)≤horizontal b u₁∧2*(u₁-3)+1≤vertical u₁ ∧
   7≤vertical u₁):=by
 unfold core narrow at h
 unfold horizontal vertical
 split_ifs<;>omega
structure Tile(B:Box Coord) (s t:ℕ):Prop extends Room B where
 x:B.a=6*s
 y:B.b=6*t
 speed:af0 B 6 s t
theorem afH(ht:0<t)(hs:t<s):∃B:Box Coord,Tile B s t:=by
 have hh:6*t≤6*s:=Nat.mul_le_mul_left _ hs.le
 have h:=standard ht hh
 exact⟨aox (6*s) t ht hh,⟨h,Nat.mul_lt_mul_of_pos_left hs Dp,
  dvd_mul_right ..⟩,rfl,rfl,⟨h.first,h.second,by decide,ht.trans hs,ht,le_rfl,le_rfl⟩⟩
def agx(b u a w:ℕ):ℚ:=
 let s:=horizontal b u
 let t:=vertical u
 (rate b u:ℚ)^2*aae.mixed s t b u a w
theorem Tile.a5c(hx:Tile B₁ (horizontal b u₁) (vertical u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w=agx b u₁ a w:=by
 unfold ticket aaa.aeP.charge agx
 rw[hx.x,hx.y]
 unfold aae.mixed
 push_cast
 ring
end aaa.aap
end
end
section
/-! Use integer prices rounded upwards in units of one million labels. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
def aaL(b u a w:ℕ):ℕ:=
 let s:=horizontal b u
 let t:=vertical u
 rate b u^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def aav(b u a w:ℕ):ℕ:=(aaL b u a w+35999999)/36000000
def aaw(b u:ℕ):=aav b u (b-1) (u-2)
def a4T(b u:ℕ):=aaP b u/1000000-(aaq.fee b u b u+719999999)/720000000-18
theorem aaM(ht:vertical u₁≤horizontal b u₁)(a w:ℕ):
  (aaL b u₁ a w:ℚ)=36*agx b u₁ a w:=by
 have he:11*u₁*w*vertical u₁ ≤
   (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*horizontal b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Dp))
 unfold aaL agx
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
theorem aa4(hp:core b u₁)(a w:ℕ):
  agx b u₁ a w≤1000000*(aav b u₁ a w:ℚ):=by
 have he:=aaM (aay hp).2.2.2.2.2.1.le a w
 have hh:(aaL b u₁ a w:ℚ)≤36000000*(aav b u₁ a w:ℚ):=by
  exact_mod_cast (show aaL b u₁ a w≤36000000*aav b u₁ a w by unfold aav;omega)
 linarith only[he,hh]
theorem a4U(hx:aaI u₁≤a4T b u₁):
  1000000*((a4T b u₁:ℚ)+18)+aeP.discard b u₁≤aaP b u₁:=by
 have h:720*(1000000*(a4T b u₁+18))+aaq.fee b u₁ b u₁≤720*aaP b u₁:=by
  unfold a4T at *
  unfold aaI at hx
  split at hx<;>omega
 have h':720*(1000000*((a4T b u₁:ℚ)+18))+(aaq.fee b u₁ b u₁:ℚ)≤720*(aaP b u₁:ℚ):=by
  exact_mod_cast h
 rw[ae4] at h'
 unfold aeP.discard
 linarith only[h']
end aaa.aap
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem a5e(hm:Model B₁ H b 5)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 3)(hb:b-1≤s)
  (ht:I₀⊆family.aaR)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117765/(6:ℚ)) ∧
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117765^2/(6:ℚ)^2):=by
 have h₁:=g.afn.aay.2.2.2.1
 have h₂:=g.afn.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=afP.aPP (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.afn
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117765:=by exact_mod_cast g.afn.aay.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117765:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.agK (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
theorem afI(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:core b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:aeU k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.aeS H I₀ J (fun _=>1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117765/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=aay hp
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈afE (J z) 1:=fun z hz=>by
  rw[afF,aeval_eq_eval];exact h.afN z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 by_cases hu:u₁=5
 · subst u₁
   obtain⟨ha,hb⟩:=a5e hm g hx hs h.inside h.afN he
   rw[rate,ite_eq_left rfl,Nat.cast_ofNat]
   exact⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩
 obtain⟨h₃,h₄,h₅⟩:=hg hu
 have hB:aB3 B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.aj4] at hj
 rw[rate,ite_eq_right hu]
 exact hB.aCF g.afn Dp hj h₁ h₂ (by positivity)
  (hB.a4M g.afn g.properties hj ht₀ ht hr h.afN he hb h₅ hv.le hw)
end aaa.aap
end
end
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem field(hp:Prime H):
  ∃(Φ:Type) (_:Field Φ) (_:Algebra E Φ) (φ:MvPolynomial Coord E →ₐ[E] Φ),
   aab.principal φ H∧Fractions φ.toRingHom:=by
 obtain⟨L,hL,ρ,he,hf⟩:=agh (Ideal.span {H})
  (Ideal.isPrime_span_singleton_of_prime hp)
 let _:Algebra E L:=(ρ.comp MvPolynomial.C).toAlgebra
 let φ:MvPolynomial Coord E →ₐ[E] L:={ ρ with commutes':=fun _=>rfl }
 refine⟨L,hL,inferInstance,φ,fun P=> ?_,hf⟩
 rw[←Ideal.mem_span_singleton,he,RingHom.mem_ker]
 rfl
def aeZ(H:MvPolynomial Coord E)(J:K→ Coord→E)(I:Finset K):=
 I.filter fun z=>eval (J z) (pderiv 3 H)≠0
theorem ae0(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁):
  1000000*((a4T b u₁:ℚ)+18)<(aeZ H J I₀).card ∧
  60000000000000000≤(aeZ H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(aeZ H J I₀).card):=by
 have hs:=h.singular g.toSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (aeZ H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((a4T b u₁:ℚ)+18)<(aeZ H J I₀).card:=by
  linarith only[hs,hc,a4U hx,(Nat.cast_lt.mpr hn:(aaP b u₁:ℚ)<I₀.card)]
 refine⟨ht,?_⟩
 have h₁:1000000*(a4T b u₁+18)<(aeZ H J I₀).card:=by exact_mod_cast ht
 unfold aaI at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
private theorem a5i(hp:core b u₁):
  13700000000000*(vertical u₁)^2*b≤1000000*(a4T b u₁+18):=by
 have hb₁:=(aay hp).1
 have hb₂:=(aay hp).2.1
 have hu₁:=(aay hp).2.2.1
 have hu₂:=(aay hp).2.2.2.1
 unfold core narrow at hp
 interval_cases u₁<;>interval_cases b<;>first | decide | omega
theorem regular(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117765/6):=by
 have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
 have ht':1000000*(a4T b u₁+18)<(aeZ H J I₀).card:=by
  exact_mod_cast (ae0 h g hn hx).1
 have ht:=(a5i hp).trans_lt ht'
 have ht₀:1<(aeZ H J I₀).card:=by
  have h₀:=(ae0 h g hn hx).2.1
  omega
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=aay hp
 obtain⟨B,hB⟩:=afH hv hs'
 have hT:=afI hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=afa (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
end aaa.aap
end
end
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem select(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  unfold radius
  split
  · subst u₁
    exact Plane.aPD hφ hf hsep hd hSet.model.law (hm rfl)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
end aaa.aap
end
end
section
/-! A positive reciprocal product is convex on the positive quadrant. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{α β x y x' y' z z' θ:ℚ}
def aax(θ x y:ℚ):=(1-θ)*x+θ*y
theorem aax.mono(h:0≤θ)(h':θ≤1)(hx:x≤x')(hy:y≤y'):
  aax θ x y≤aax θ x' y':=
 add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'))
  (mul_le_mul_of_nonneg_left hy h)
@[simp] theorem aax.self (θ x:ℚ):aax θ x x=x:=by unfold aax;ring
theorem aax.add(θ x y x' y':ℚ):
  aax θ x y+aax θ x' y'=aax θ (x+x') (y+y'):=by unfold aax;ring
theorem aax.scale(z θ x y:ℚ):
  z*aax θ x y=aax θ (z*x) (z*y):=by unfold aax;ring
theorem aax.lt(h:0≤θ)(h':θ≤1)(hx:x<z)(hy:y<z):
  aax θ x y<z:=by
 have hm:=aax.mono h h' (le_max_left x y) (le_max_right x y)
 rw[aax.self] at hm
 exact hm.trans_lt (max_lt hx hy)
theorem aax.pos(h:0≤θ)(h':θ≤1)(hx:0<x)(hy:0<y):
  0<aax θ x y:=by
 have hm:=aax.mono h h' (min_le_left x y) (min_le_right x y)
 rw[aax.self] at hm
 exact(lt_min hx hy).trans_le hm
theorem a5b(hx:0<x)(hy:0<y):3-x-y≤1/(x*y):=by
 rw[le_div_iff₀ (mul_pos hx hy)]
 rcases le_total 0 ((x-1)*(y-1)) with h|h
 · linarith only[h,mul_nonneg (sq_nonneg (x-1)) hy.le,mul_nonneg (sq_nonneg (y-1)) hx.le]
 · linarith only[mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le h,sq_nonneg (1-x*y)]
def support(α β x y:ℚ):=(3-x/α-y/β)/(α*β)
theorem support.le(ha:0<α)(hb:0<β)(hx:0<x)(hy:0<y):
  support α β x y≤1/(x*y):=by
 have he:=div_le_div_of_nonneg_right (a5b (div_pos hx ha) (div_pos hy hb))
  (mul_pos ha hb).le
 refine he.trans_eq ?_
 field_simp
theorem support.a4S(α β x y x' y' θ:ℚ):
  support α β (aax θ x x') (aax θ y y') =
   aax θ (support α β x y) (support α β x' y'):=by
 unfold support aax
 ring
theorem a5d(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y'):
  1/(aax θ x x'*aax θ y y')≤aax θ (1/(x*y)) (1/(x'*y')):=by
 have ha:=aax.pos h h' hx hx'
 have hb:=aax.pos h h' hy hy'
 have hm:=aax.mono h h' (support.le ha hb hx hy) (support.le ha hb hx' hy')
 rw[←support.a4S,support,div_self ha.ne',div_self hb.ne',
  show(3:ℚ)-1-1=1 by norm_num] at hm
 exact hm
theorem fraction(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0≤z):
  z/(aax θ x x'*aax θ y y')≤aax θ (z/(x*y)) (z/(x'*y')):=by
 have he:=mul_le_mul_of_nonneg_left (a5d h h' hx hx' hy hy') hz
 rw[aax.scale z,mul_one_div,mul_one_div,mul_one_div] at he
 exact he
end aaa.aap
end
end
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def Cut(c m n t:ℕ)(x y z r:ℚ):=
 (m:ℚ)/(x*r)+n/r+t/(y*z)<c
variable{θ x y z x' y' z' R R':ℚ}
theorem Cut.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Cut c m n t x y z R)(h₁:Cut c m n t x' y' z' R'):
  Cut c m n t (aax θ x x') (aax θ y y') (aax θ z z') (aax θ R R'):=by
 have hm:=fraction h h' hx hx' hR hR' (Nat.cast_nonneg m)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[aax.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' hy hy' hz hz' (Nat.cast_nonneg t)
 have hs:=add_le_add (add_le_add hm hn) ht
 rw[aax.add,aax.add] at hs
 exact hs.trans_lt (aax.lt h h' h₀ h₁)
def a4X(c m n t x y z r:ℕ):=
 decide (890*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem a4Y(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:a4X c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/890):=by
 simp only[a4X,decide_eq_true_eq] at h
 have he:890*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
def aaA(c m n t x y z r:ℕ):=
 decide (890*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem aaB(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:aaA c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/890):=by
 simp only[aaA,decide_eq_true_eq] at h
 have he:890*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
def both(b u a w l:ℕ):=2*l*aav b u a w
def aaE(b u l:ℕ):=l*aaw b u
structure aai(b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut (a4T b u) (890*(both b u a w l+aaE b u l)) (aaE b u l)
  (890*both b u a w l*47205) y (y-890*k) y (y/890)
 aau:Cut (a4T b u) (890*(both b u a w l+aaE b u l)) (aaE b u l)
  (890*both b u a w l*aaN u) y (y-890*k) e (y/890)
theorem aai.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:aai b u a w l e x y)(h₁:aai b u a w l e x' y'):
  aai b u a w l e (aax θ x x') (aax θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:aax θ (y/890) (y'/890)=aax θ y y'/890:=by unfold aax;ring
 have hD:aax θ (y-890*x) (y'-890*x')=aax θ y y'-890*aax θ x x':=by unfold aax;ring
 constructor
 · exact(aax.self θ 0).symm.le.trans (aax.mono h h' hx hx')
 · have hd:=aax.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(aax.mono h h' h₀.cap h₁.cap).trans_eq (aax.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.aaK h₁.aaK
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.aau h₁.aau
   rwa[hY,hD,aax.self] at hr
end aaa.aap
end
end
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{μ τ κ y:ℚ}
def aaX(b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=aaE b u l
 decide (890*k<y∧y≤890*l) &&
  aaA (a4T b u) (890*(m+n)) n (890*m*47205) y (y-890*k) y y &&
  aaA (a4T b u) (890*(m+n)) n (890*m*aaN u) y (y-890*k) e y
theorem aaZ(he:0<e)(h:aaX b u a w l e k j=true):
  aai b u a w l e k j:=by
 simp only[aaX,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=aaB ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def aal(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (890*(m+n)) n (890*m*47205) y (y-890*k) y (y/890))
  (hd:Cut c (890*(m+n)) n (890*m*t) y (y-890*k) e (y/890)):
  aal c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890):=by
 unfold Cut at hc hd
 have hpay:(((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold aal
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/890-k=(y-890*k)/890:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem a4Z(hp:0<y)(he:0<e)
  (hc:Cut c (890*(m+n)) n (890*m*47205) y (y-890*k) y (y/890))
  (hd:Cut c (890*(m+n)) n (890*m*t) y (y-890*k) e (y/890)):
  aal c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890):=by
 unfold Cut at hc hd
 have hpay:(((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold aal
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/890-k=(y-890*k)/890:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem aai.slope(he:0<e)(h:aai b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aal (a4T b u) (both b u a w l) (aaE b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
end aaa.aap
end
end
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open aaq
variable{μ τ:ℚ}
theorem aal.abe(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:aal (a4T b u) (both b u a w l) (aaE b u l) k μ τ):
  aaf.shared l k μ τ (agx b u a w) (agx b u (b-1) (u-2)) ≤
   1000000*((a4T b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*agx b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*agx b u (b-1) (u-2)≤1000000*x*(aaE b u l:ℚ):=by
  unfold aaE aaw
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(aaE b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aan(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧aai b u a w l e k y
end aaa.aap
end
end
section
/-! Integer radii between consecutive interpolation nodes and their total contribution. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
structure Node where
 step:ℕ
 level:ℕ
def march(k i x:ℕ):List Node→ℕ
 | []=>x
 | ⟨j,y⟩ :: xs=>
  if k≤j then x+(k-i)*(y-x)/(j-i) else march k j y xs
def bdr(u q i x:ℕ)(xs:List Node)(t:ℕ):=march (q*t/(6*radius u)) i x xs
def vol(a w t:ℕ):=
 let r:=t%2
 let m:=(t+6-3*r)/6
 (w+1-t)*m*(2*a+1+r+m-w)/2
def count(a w b u q t:ℕ):=
 vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)
def total(a w b u q i x:ℕ)(xs:List Node):=
 adI.loop (fun t=>count a w b u q t*bdr u q i x xs t) (w+1)
end aaa.aap
end
end
section
/-! Round the ordinate down and allow any cutoff up to the first tested abscissa. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem aa5(a b:ℕ)(hb:0<b):
  (a:ℚ)/b<(a/b:ℕ)+1:=by
 rw[div_lt_iff₀ (by exact_mod_cast hb:(0:ℚ)<b)]
 exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
theorem aai.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:aai b u a w l e i x)(h₁:aai b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   aai b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:aax θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold aax θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:aax θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold aax θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ aai.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
def chain(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aaX b u a w l e j y &&
   chain b u a w l e j y xs
theorem a4W(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:chain b u a w l e i x xs=true)(ho:aai b u a w l e i x):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1∧aai b u a w l e s z:=by
 induction xs generalizing i x with
 | nil=>
  rw[chain,decide_eq_true_eq] at h
  exact⟨i,x,hk.trans h,by rw[march];linarith,ho⟩
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  · rename_i hkj
    exact aai.segment he hi hx hkj ho (aaZ he hj)
  · exact ih hh (aaZ he hj)
theorem a4R(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chain b u a w l e i x xs=true)(ho:aaX b u a w l e i x=true):
  aan b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=a4W he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (aaZ he ho)
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius u)]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
end aaa.aap
end
end
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open adI Biv abk.Geometry.anM
def tails(w t:ℕ):=(aru w).filter (fun x=>2*x.2.1+3*x.2.2.1=t)
theorem a5f(a w q t:ℕ):
  (aab.row a w q t).card =
   if q≤t then ∑x∈tails w (t-q),(a+1-atb x) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if aab.tail x+q=t then 1 else 0
   have he:(aab.row a w q t).card= ∑x∈adI.entries a w w,f x:=by
    simp[f,aab.row]
   rw[he,tails,sum_filter]
   refine aG8 a w _ _ fun b c d s _=> ?_
   simp_rw [f,aab.aen]
   change ∑_∈range (a+1-(b+c+d)),(if 2*c+3*d+q=t then 1 else 0) =
    (if 2*c+3*d=t-q then a+1-(b+c+d) else 0)
   simp[show(2*c+3*d+q=t)=(2*c+3*d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
def num(t:ℕ):=(t+6-3*(t%2))/6
def arP(t i:ℕ):=t%2+2*i
def second(t i:ℕ):=(t-3*arP t i)/2
def aeX(w t:ℕ)(p:ℕ×ℕ):Cell:=
 (p.2,second t p.1,arP t p.1,w-t-p.2)
theorem a5g:(b,c,d,s)∈tails w t↔b+2*c+3*d+s=w∧2*c+3*d=t:=by
 rw[tails,mem_filter,art]
theorem parameters(hi:i<num t):2*second t i+3*arP t i=t:=by
 unfold second arP
 unfold num at hi
 omega
theorem tail_sum(a w t:ℕ):
  ∑x∈tails w t,(a+1-atb x) =
   ∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+arP t i)):=by
 symm
 rw[←sum_product']
 refine sum_bij' (fun x _=>aeX w t x) (fun y _=>(y.2.2.1/2,y.1))
  ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨i,j⟩ hij
   simp only[mem_product,mem_range] at hij
   rw[aeX,a5g]
   have he:=parameters hij.1
   exact⟨by simp only;omega,he⟩
 · rintro ⟨b,c,d,s⟩ h
   rw[a5g] at h
   simp only[mem_product,mem_range,num]
   refine⟨(Nat.le_div_iff_mul_le (by decide:0<6)).mpr ?_,by omega⟩
   have hd:t%2=d%2:=by omega
   omega
 · rintro ⟨i,j⟩ _
   simp only[aeX,arP,Prod.mk.injEq,and_true]
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[a5g] at h
   simp only[aeX,second,arP,Prod.mk.injEq,true_and]
   omega
end aaa.aap
end
end
section
/-! Sum the affine lengths of the value-coordinate fibers in each slice. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
theorem a4V{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
theorem a4Q(m k:ℕ):
  ∑i∈range m,(k+1+2*i)=m*(k+m):=by
 rw[sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
  mul_comm 2 (∑i∈range m,i),sum_range_id_mul_two]
 cases m with
 | zero=>simp
 | succ m=>rw[Nat.succ_sub_one];ring
theorem cross(ha:w≤a)(hi:i<num t):
  2*(∑j∈range (w+1-t),(a+1-(j+second t i+arP t i))) =
   (w+1-t)*(2*a+1+t%2-w+1+2*i):=by
 refine a4V fun j hj=> ?_
 have h:=parameters hi
 have hh:arP t i=t%2+2*i:=rfl
 omega
theorem volume(ha:w≤a)(t:ℕ):
  ∑x∈tails w t,(a+1-Biv.atb x)=vol a w t:=by
 rw[tail_sum]
 have he:
   2*(∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+arP t i))) =
    (w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),←mul_sum,a4Q,
   mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
 change _=(w+1-t)*(num t)*(2*a+1+t%2+num t-w)/2
 rw[←he,Nat.mul_div_cancel_left _ Dp]
theorem count_eq(ha:w≤a)(ht:w-u≤a-b)(q t:ℕ):
  aab.increment a w b u q t=count a w b u q t:=by
 rw[aab.increment,a5f,a5f,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
  volume ht,count]
theorem a5h(ha:w≤a)(ht:w-u≤a-b)(q i x:ℕ)(xs:List Node):
  ∑t∈range (w+1),aab.increment a w b u q t*bdr u q i x xs t =
   total a w b u q i x xs:=by
 rw[total,adI.loop_eq]
 simp_rw [count_eq ha ht]
end aaa.aap
end
end
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def start(u:ℕ):=if u=5 then 5 else 3
structure Page(b u a w l e c:ℕ):Prop where
 floor:aaI u≤a4T b u
 small:b*a<2130706433
 aaR:a≤l
 bound:l<18000000
 positive:0<e
 aaS:w≤a
 residual:w-u≤a-b
 abd:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),aab.increment a w b u q t*r t)≤c ∧
   ∀t≤w,aan b u a w l e q t (r t)
def a5a(b u a w l e i x:ℕ)(xs:List Node):=
 decide (aaI u≤a4T b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && aaX b u a w l e i x && chain b u a w l e i x xs
theorem page{x:ℕ}{xs:List Node}
  (h:a5a b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→total a w b u q i x xs≤c):
  Page b u a w l e c:=by
 simp only[a5a,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩,hc⟩:=h
 refine⟨hf,hb,hl,hh,he,ha,ht,fun q hi hq=>
  ⟨bdr u q i x xs,?_,fun t hw=>a4R he hq hw hc hn⟩⟩
 exact(a5h ha ht q i x xs).le.trans (hs q hi hq)
end aaa.aap
end
end
section
/-! A contact triangle at all regular samples contradicts the two pole budget inequalities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem aPM(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Page b u₁ a w l e c)
  (hs:aan b u₁ a w l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho⟩:=hs
 obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
 refine(ad3.abe hp page.bound hμ hk).not_gt
  (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
   hμ hk hτ hu ?_)
 intro z hz i j hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
 have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
 have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
 obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i j h₅ h₆
end aaa.aap
end
end
end
section
section
/-! Construct each regular contact triangle with its own set of designated grid hits. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
structure Trace(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:ajz k):Prop where
 positive:0<D.natDegree
 anE:D.natDegree≤890
 fits:adI.ajh fam (131071+D.natDegree)
 agI:∀i,IsCoprime D (aGn (aSW ρ i))
 clean:IsCoprime D S.determinant
 residue:∀z∈fam.aaR,S.residue D (ρ z) ((fam.g z).map ρ)
namespace Trace
variable(τ:Trace ρ fam D S)
include τ
theorem short:D.natDegree≤890:=τ.anE.trans (by decide)
theorem wide:D.natDegree≤890:=τ.short.trans (by decide)
theorem nonzero:D≠0:=fun he=>τ.positive.ne' (by rw[he,Polynomial.natDegree_zero])
theorem hit(hz:z∈fam.aaR)(hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178276 ∧
   aeV.Hit (aSW ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (akH (aSW ρ) J*D)
    (131071+D.natDegree) (178276-(131071+D.natDegree)) δ 47205:=by
 obtain⟨J,hJ,akt⟩:=aTj ρ fam hz
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=aK3 (aTl ρ) hp akt hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.short
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178276-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,aTl ρ,by omega,hp,?_,akt,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[akI,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(akJ _ _ (aTl ρ) i).mpr hi,zero_mul]
theorem a5q(ha:Biv.allowed (131071+D.natDegree)
  (altitude (131071+D.natDegree) H) m e)(hc:J.card=178276)(a:ℕ):
  ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a +
   e*(altitude (131071+D.natDegree) H+(178276-(131071+D.natDegree))) =
   m*J.card+D.natDegree*a:=by
 rw[hc,←Nat.add_sub_assoc ha.1]
 unfold ajr
 have h:=ha.fee
 omega
end Trace
end aaa.aap
end
end
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
end aaa.aap
end
end
section
/-! Interpolate the pole surplus on the trapezoid of allowable heights and pole degrees. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Biv aab adI
variable{L δ i' h' k':ℕ}
def amg(b u a w l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 aDc l a w b u n h δ c<amv l a w b u n L h
theorem amg.linear(hp:0<p+q)
  (hj:aTy p q i j k)(hh:aTy p q i' h' k')
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:amg b u a w l m e δ c i i')(h₁:amg b u a w l m e δ c k k'):
  amg b u a w l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (aHc (a-b) (w-u))).add
  (aTy.fixed p q (131071*aFP a w))).add (hh.right (aFV a w))).add
  (aTy.fixed p q (262144*δ))).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (aGP a w))
 have hs:=(((((ht.right (aHc a w)).add (hj.right (aHc (a-b) (w-u)))).add
  (aTy.fixed p q (131071*aFP (a-b) (w-u)))).add
  (hh.right (aFV (a-b) (w-u)))).scale (l+1)).add (hh.right (aGP (a-b) (w-u)))
 exact hr.below.strict hs hp h₀ h₁
theorem a5n(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤890):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem a5s(hh:h≤890)(hline:aTy p q 0 h 890)(hi:i=131071*b∨131961*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i (131961*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131961))]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131961 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
theorem a5o(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤890):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem a5t(hh:h≤890)(hline:aTy p q 0 h 890)(hi:i=131071*b∨131961*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i (131961*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131961))]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131961 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
end aaa.aap
end
end
section
/-! Four verified corners imply all integer heights on each step. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Biv aab adI
variable{L δ:ℕ}
theorem amg.a5y(hs:allowed 131071 j m e)
  (hi:i=131071*b∨131961*b≤ i)(hj:max i (131961*b)≤j)
  (h₀:amg b u a w l m e δ c i 0)(h₁:amg b u a w l m e δ c (max i (131961*b)) 890)
  (h₂:amg b u a w l m e δ c j 0)(h₃:amg b u a w l m e δ c j 890)
  (hh:h≤890)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  amg b u a w l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=a5n hs (hh₀.trans hr) hh
 have hy:=a5n hs le_rfl hh
 have hA:=amg.linear hp (a5s hh hq hi) hq
  (a5n hs (hl.trans hr) (by decide)) hx
  (a5n hs hj le_rfl) h₀ h₁
 have hB:=amg.linear hp (aTy.fixed p q j) hq
  (a5n hs le_rfl (by decide)) hy
  (a5n hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact amg.linear hp hr' (aTy.fixed r s h) hx (a5n hs hr hh) hy hA hB
def corner(b u a w l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 decide ((l+1)*(n*aiJ (a-b) (w-u)+131071*aFQ a w+h*aFW a w+262144*δ+c)
  +h*aGQ a w <
  (l+1)*(n*aiJ a w+L*aiJ (a-b) (w-u)+131071*aFQ (a-b) (w-u)+
   h*aFW (a-b) (w-u))+h*aGQ (a-b) (w-u))
theorem a5p(ha:w≤a)(ht:w-u≤a-b)(hc:corner b u a w l m e δ c L h=true):
  amg b u a w l m e δ c L h:=by
 unfold amg
 dsimp only[aDc,amv]
 rw[aGo ha,aGo ht,aFR ha,aFR ht,aFX ha,aFX ht,
  aGR ha,aGR ht]
 exact of_decide_eq_true hc
end aaa.aap
end
end
section
/-! Check a finite list of pole interpolation intervals together with its common tail budget. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Biv aab adI
variable{L δ:ℕ}
structure Block where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
def Block.as3(b u a w l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i (131961*b)) 890 &&
  corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j 890 &&
  aTF b u a w m e δ
def a5k(b u a w l d c L h:ℕ):=
 ∃m e δ,d≤e∧allowed (131071+h) L m e∧aji b u L h l a w m e δ c
theorem Block.sound{x:Block}(p:Page b u a w l d c)
  (hx:x.as3 b u a w l d c i=true)(hh:h≤890)(hl:i≤L)(hr:L≤x.top)
  (hd:(131071+h)*b≤L):
  a5k b u a w l d c L h:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[as3,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨m,e,δ,he,a5n ha hr hh,aTG hm,p.aaS,p.residual,p.aaR,hw,
  amg.a5y ha hi hj (a5p p.aaS p.residual h₀)
   (a5p p.aaS p.residual h₁) (a5p p.aaS p.residual h₂)
   (a5p p.aaS p.residual h₃) hh hl hr hd⟩
def a5r(b u a w l d c:ℕ):ℕ→ List Block→Bool
 | i,[]=>decide ((b+u)*178276< i)
 | i,x::xs=>x.as3 b u a w l d c i && a5r b u a w l d c (x.top+1) xs
def a5l(b u:ℕ):= ∃a w l d c,Page b u a w l d c ∧
 ∀h L,h≤890→(131071+h)*b≤L→ L≤(b+u)*178276→a5k b u a w l d c L h
end aaa.aap
end
end
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
end aaa.aap
end
end
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
open abk.a5m abk.a5m.Orbit
theorem a5v[IsAlgClosed k](hn:n≤P.natDegree):
  ∃D:Polynomial k,D∣P∧D.natDegree=n:=by
 induction n generalizing P with
 | zero=>exact⟨1,one_dvd _,Polynomial.natDegree_one⟩
 | succ n ih=>
  have hp:P.natDegree≠0:=by omega
  obtain⟨x,hx⟩:=IsAlgClosed.exists_root P (Polynomial.degree_ne_of_natDegree_ne hp)
  have he:P≠0:=fun hz=>hp (by rw[hz,Polynomial.natDegree_zero])
  obtain⟨Q,hQ⟩:=Polynomial.dvd_iff_isRoot.mpr hx
  rw[hQ] at he hn
  rw[Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
   Polynomial.natDegree_X_sub_C] at hn
  obtain⟨D,hD,hf⟩:=ih (P:=Q) (by omega)
  have hd:D≠0:=ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul he) hD
  refine⟨(Polynomial.X-Polynomial.C x)*D,?_,?_⟩
  · rw[hQ]
    exact mul_dvd_mul_left _ hD
  rw[Polynomial.natDegree_mul (left_ne_zero_of_mul he) hd,
   Polynomial.natDegree_X_sub_C,hf,add_comm]
def axis(ρ:K →+* k)(F:a5j)(V:Polynomial K)(w:K):ajz k:=
 ⟨(F 0).map ρ,(F 1-F 0).map ρ,V.map ρ,ρ w⟩
variable{B V:Polynomial K}{F:a5j}{w₀:K}
end aaa.aap
end
end
section
/-! Evaluate each secant only on its own interval of rows. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def stop(w u q j:ℕ):=min (w+1) (((j+1)*(6*radius u)-1)/q+1)
theorem a5x(hi:i≤j):stop w u q i≤stop w u q j:=by
 exact min_le_min le_rfl (Nat.add_le_add_right
  (Nat.div_le_div_right (Nat.sub_le_sub_right
   (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi _)) _)) _)
theorem a5w(hq:0<q)(ht:t<w+1):
  t<stop w u q j↔q*t/(6*radius u)≤j:=by
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hp:=Nat.mul_pos (Nat.succ_pos j) hr
 rw[stop,lt_min_iff,and_iff_right ht,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hq,
  ←Nat.lt_succ_iff (n:=j),Nat.div_lt_iff_lt_mul hr,Nat.mul_comm t q]
 simp only[Nat.succ_eq_add_one] at hp ⊢
 omega
def run(a w b u q r i x:ℕ):List Node→ℕ
 | []=>adI.loop (fun n=>count a w b u q (r+n)*x) (w+1-r)
 | ⟨j,y⟩ :: xs=>
  let s:=stop w u q j
  adI.loop (fun n=>
   let t:=r+n
   count a w b u q t*(x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
   run a w b u q s j y xs
variable{x:ℕ}{xs:List Node}
theorem run_eq(hq:0<q)(hr:r≤stop w u q i)
  (h:chain b u a w l e i x xs=true):
  run a w b u q r i x xs =
   ∑t∈Ico r (w+1),count a w b u q t*bdr u q i x xs t:=by
 induction xs generalizing r i x with
 | nil=>
  rw[run,adI.loop_eq,sum_Ico_eq_sum_range]
  rfl
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi:r≤stop w u q j:=hr.trans (a5x h.1.1.1.le)
  have hs:stop w u q j≤w+1:=min_le_left ..
  rw[run,←sum_Ico_consecutive _ hi hs,ih le_rfl h.2,adI.loop_eq]
  refine congrArg₂ (·+·) ?_ ?_
  · rw[sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn=> ?_
    have ht:r+n<stop w u q j:=by rw[mem_range] at hn;omega
    rw[bdr,march,ite_eq_left ((a5w hq (ht.trans_le hs)).mp ht)]
  · refine sum_congr rfl fun t ht=> ?_
    obtain⟨hs,ht⟩:=mem_Ico.mp ht
    simp only[bdr,march,ite_eq_right (mt (a5w hq ht).mpr (not_lt.mpr hs))]
theorem a5u(h:a5a b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→ run a w b u q 0 i x xs≤c):
  Page b u a w l e c:=by
 refine page h fun q hi hq=> ?_
 have hp:0<q:=by unfold start at hi;split at hi<;>omega
 rw[a5a,Bool.and_eq_true] at h
 have he:=hs q hi hq
 rw[run_eq hp (Nat.zero_le _) h.2,←range_eq_Ico] at he
 rw[total,adI.loop_eq]
 exact he
end aaa.aap
end
end
section
/-! Split lengthy lists of interpolation intervals into bounded kernel checks. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def Coverage(b u a w l d c i j:ℕ):=
 ∀h L,h≤890→(131071+h)*b≤L→i≤L→ L<j→a5k b u a w l d c L h
def pack(b u a w l d c j:ℕ):ℕ→ List Block→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.as3 b u a w l d c i && pack b u a w l d c j (x.top+1) xs
theorem agree{xs:List Block}(p:Page b u a w l d c)
  (hx:pack b u a w l d c j i xs=true):Coverage b u a w l d c i j:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L hh hd hl hr
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L hh hd hl hr
  by_cases he:L≤x.top
  · exact x.sound p hx.1 hh hl he hd
  exact ih hx.2 h L hh hd (by omega) hr
theorem Coverage.join(h₀:Coverage b u a w l d c i j)(h₁:Coverage b u a w l d c j k):
  Coverage b u a w l d c i k:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with he|he
 · exact h₀ h L hh hd hl he
 exact h₁ h L hh hd he hr
theorem assemble(p:Page b u a w l d c)
  (hg:Coverage b u a w l d c (131071*b) ((b+u)*178276+1)):a5l b u:=by
 refine⟨a,w,l,d,c,p,fun h L hh hd hr=>hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
 exact(Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd
end aaa.aap
end
end
end
section
noncomputable section
namespace aaa.aap
section
set_option backward.isDefEq.respectTransparency false
open Finset bgm Biv aab adI
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable{L δ i' h' k':ℕ}
theorem fxf(x:Shape)(n:ℕ):
  aab.tail (Trim.fu2 n x)=aab.tail x+3*n:=by
 rw[aen,aen,Trim.fvR]
 simp only[Trim.fu2,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega
theorem fxg(h:bgm.ajh a w z)(q t:ℕ):
  (aab.row a w q t).card=(fwc a w z q t).card +
   (aab.row (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t).card:=by
 have hs:=Trim.fvk (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega)
  h.first (fun x=>if aab.tail x+q=t then (1:ℕ) else 0)
 have he (x:Shape):aab.tail (Trim.fu2 (z+1) x)+q=aab.tail x+(q+3*(z+1)):=by
  rw[fxf];omega
 simp only[he,Nat.sub_sub] at hs
 simpa[aab.row,fwc,Nat.sub_sub] using hs
def fxl(a w z q t:ℕ):=
 (if q≤t then vol a w (t-q) else 0) -
  (if q+3*(z+1)≤t then vol (a-(z+1)) (w-3*(z+1)) (t-(q+3*(z+1))) else 0)
theorem fxk(h:bgm.ajh a w z)(q t:ℕ):
  (fwc a w z q t).card=fxl a w z q t:=by
 rw[fxl,←volume h.aTs,←volume h.small,←a5f,←a5f,fxg h,Nat.add_sub_cancel]
def fw5(a w z b u q t:ℕ):=
 fxl a w z 0 t-fxl (a-b) (w-u) (z-2) q t
def fxi(a w z b u q i x:ℕ)(xs:List Node):=
 adI.loop (fun t=>fw5 a w z b u q t*bdr u q i x xs t) (w+1)
theorem fxj(ha:bgm.ajh a w z)(ht:bgm.ajh (a-b) (w-u) (z-2))(q i x:ℕ)(xs:List Node):
  ∑t∈range (w+1),aaQ a w z b u q t*bdr u q i x xs t =
   fxi a w z b u q i x xs:=by
 rw[fxi,adI.loop_eq]
 simp_rw [aaQ,fw5,fxk ha,fxk ht]
def biF(a w z:ℕ):=
 decide (w≤a∧3*(z+1)≤w∧aGQ (a-(z+1)) (w-3*(z+1))≤aGQ a w)
theorem biG(h:biF a w z=true):bgm.ajh a w z:=by
 rw[biF,decide_eq_true_eq] at h
 exact⟨h.1,h.2.1,h.2.2⟩
structure fw0(b u a w z l e c:ℕ):Prop where
 floor:aaI u≤a4T b u
 small:b*a<2130706433
 aaR:a≤l
 bound:l<18000000
 positive:0<e
 aaS:bgm.ajh a w z
 residual:bgm.ajh (a-b) (w-u) (z-2)
 abd:∃r:ℕ→ℕ,
  (∑t∈range (w+1),aaQ a w z b u u t*r t)≤c ∧
   ∀t≤w,aan b u a w l e u t (r t)
theorem fxb{x:ℕ}{xs:List Node}
  (h:a5a b u a w l e i x xs=true)
  (hf₁:biF a w z=true)(hf₂:biF (a-b) (w-u) (z-2)=true)
  (hs:fxi a w z b u u i x xs≤c):
  fw0 b u a w z l e c:=by
 simp only[a5a,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hf,hb,hl,hh,he,_,_⟩,hn⟩,hc⟩:=h
 have ha:=biG hf₁
 have ht:=biG hf₂
 refine⟨hf,hb,hl,hh,he,ha,ht,bdr u u i x xs,?_,fun t hw=>a4R he le_rfl hw hc hn⟩
 exact(fxj ha ht u i x xs).le.trans hs
end
section
set_option backward.isDefEq.respectTransparency false
section
open Finset bgm Biv aab adI
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable{L δ i' h' k':ℕ}
section
def biJ(a w z:ℕ):=
 let n:=a+2*w
 let v:=w-3*(z+1)
 decide (2*w≤a∧3*(z+1)≤w ∧
  aFL a w n=n*aiJ a w-1*aFQ a w ∧
  aFL (a-z-1) v n=n*aiJ (a-z-1) v-1*aFQ (a-z-1) v)
theorem biK(h:biJ a w z=true):biy a w z (a+2*w):=by
 simp only[biJ,decide_eq_true_eq] at h
 obtain⟨ha,hw,h₁,h₂⟩:=h
 exact⟨le_rfl,Trim.balance ha (n:=w-3*(z+1)) (by omega) rfl h₁ h₂⟩
def fw8(b u a w z m e δ:ℕ):=
 decide (u=6∧b≤a∧u≤w∧2≤z∧m≤a-b+2*(w-u)) &&
  biJ (a-b) (w-u) (z-2) &&
  aaq.check (Trim.fu1 a w z b u m e δ) (b+u+1)
theorem fw9(h:fw8 b u a w z m e δ=true):
  bim b u a w z m e δ:=by
 simp only[fw8,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨rfl,hb,hu,hz,hm⟩,hg⟩,hj⟩:=h
 exact⟨hb,hu,hz,⟨_,hm,biK hg⟩,fun _ hx=>
  Trim.fuU (aaq.checked hj (Nat.lt_succ_of_le hx))⟩
end
section
def fwZ(b u a w z l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 biq l a w z b u n h δ c<bip l a w z b u n L h
theorem fwZ.linear(hp:0<p+q)
  (hj:aTy p q i j k)(hh:aTy p q i' h' k')
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:fwZ b u a w z l m e δ c i i')(h₁:fwZ b u a w z l m e δ c k k'):
  fwZ b u a w z l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (mass (a-b) (w-u) (z-2))).add
  (aTy.fixed p q (131071*fw6 a w z))).add (hh.right (fw7 a w z))).add
  (aTy.fixed p q (262144*δ))).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (fxd a w z))
 have hs:=(((((ht.right (mass a w z)).add (hj.right (mass (a-b) (w-u) (z-2)))).add
  (aTy.fixed p q (131071*fw6 (a-b) (w-u) (z-2)))).add
  (hh.right (fw7 (a-b) (w-u) (z-2)))).scale (l+1)).add (hh.right (fxd (a-b) (w-u) (z-2)))
 exact hr.below.strict hs hp h₀ h₁
theorem fwZ.a5y(hs:allowed 131071 j m e)
  (hi:i=131071*b∨131961*b≤ i)(hj:max i (131961*b)≤j)
  (h₀:fwZ b u a w z l m e δ c i 0)(h₁:fwZ b u a w z l m e δ c (max i (131961*b)) 890)
  (h₂:fwZ b u a w z l m e δ c j 0)(h₃:fwZ b u a w z l m e δ c j 890)
  (hh:h≤890)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  fwZ b u a w z l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=a5o hs (hh₀.trans hr) hh
 have hy:=a5o hs le_rfl hh
 have hA:=fwZ.linear hp (a5t hh hq hi) hq
  (a5o hs (hl.trans hr) (by decide)) hx
  (a5o hs hj le_rfl) h₀ h₁
 have hB:=fwZ.linear hp (aTy.fixed p q j) hq
  (a5o hs le_rfl (by decide)) hy
  (a5o hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact fwZ.linear hp hr' (aTy.fixed r s h) hx (a5o hs hr hh) hy hA hB
def fw3(b u a w z l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 decide ((l+1)*(n*bju (a-b) (w-u) (z-2)+131071*bjs a w z+h*bjv a w z+262144*δ+c)
  +h*bjg a w z <
  (l+1)*(n*bju a w z+L*bju (a-b) (w-u) (z-2)+131071*bjs (a-b) (w-u) (z-2)+
   h*bjv (a-b) (w-u) (z-2))+h*bjg (a-b) (w-u) (z-2))
theorem fw4(ha:bgm.ajh a w z)(ht:bgm.ajh (a-b) (w-u) (z-2))(hc:fw3 b u a w z l m e δ c L h=true):
  fwZ b u a w z l m e δ c L h:=by
 unfold fwZ
 dsimp only[biq,bip]
 rw[ha.bju,ht.bju,ha.bjs,ht.bjs,ha.bjv,ht.bjv,ha.bjg,ht.bjg]
 exact of_decide_eq_true hc
end
section
def Block.fxc(b u a w z l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  fw3 b u a w z l m e δ c i 0 && fw3 b u a w z l m e δ c (max i (131961*b)) 890 &&
  fw3 b u a w z l m e δ c j 0 && fw3 b u a w z l m e δ c j 890 &&
  fw8 b u a w z m e δ
def fwY(b u a w z l d c L h:ℕ):=
 ∃m e δ,d≤e∧allowed (131071+h) L m e∧bgn b u L h l a w z m e δ c
theorem Block.fxh{x:Block}(p:fw0 b u a w z l d c)
  (hx:x.fxc b u a w z l d c i=true)(hh:h≤890)(hl:i≤L)(hr:L≤x.top)
  (hd:(131071+h)*b≤L):
  fwY b u a w z l d c L h:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[fxc,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨m,e,δ,he,a5o ha hr hh,fw9 hm,p.aaS,p.residual,p.aaR,hw,
  fwZ.a5y ha hi hj (fw4 p.aaS p.residual h₀)
   (fw4 p.aaS p.residual h₁) (fw4 p.aaS p.residual h₂)
   (fw4 p.aaS p.residual h₃) hh hl hr hd⟩
def bhU(b u:ℕ):= ∃a w z l d c,fw0 b u a w z l d c ∧
 ∀h L,h≤890→(131071+h)*b≤L→ L≤(b+u)*178276→fwY b u a w z l d c L h
def fwX(b u a w z l d c i j:ℕ):=
 ∀h L,h≤890→(131071+h)*b≤L→i≤L→ L<j→fwY b u a w z l d c L h
def fxa(b u a w z l d c j:ℕ):ℕ→ List Block→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.fxc b u a w z l d c i && fxa b u a w z l d c j (x.top+1) xs
theorem fw1{xs:List Block}(p:fw0 b u a w z l d c)
  (hx:fxa b u a w z l d c j i xs=true):fwX b u a w z l d c i j:=by
 induction xs generalizing i with
 | nil=>
  rw[fxa,decide_eq_true_eq] at hx
  intro h L hh hd hl hr
  omega
 | cons x xs ih=>
  rw[fxa,Bool.and_eq_true] at hx
  intro h L hh hd hl hr
  by_cases he:L≤x.top
  · exact x.fxh p hx.1 hh hl he hd
  exact ih hx.2 h L hh hd (by omega) hr
theorem fwX.join(h₀:fwX b u a w z l d c i j)(h₁:fwX b u a w z l d c j k):
  fwX b u a w z l d c i k:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with he|he
 · exact h₀ h L hh hd hl he
 exact h₁ h L hh hd he hr
theorem fw2(p:fw0 b u a w z l d c)
  (hg:fwX b u a w z l d c (131071*b) ((b+u)*178276+1)):bhU b u:=by
 refine⟨a,w,z,l,d,c,p,fun h L hh hd hr=>hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
 exact(Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd
end
end
section
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem fxe{z₀:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:fw0 b u₁ a w z₀ l e c)
  (hs:aan b u₁ a w l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho⟩:=hs
 obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
 refine(ad3.abe hp page.bound hμ hk).not_gt
  (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
   hμ hk hτ hu ?_)
 intro z hz i j hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
 have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
 have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
 obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i j h₅ h₆
end
end
end aaa.aap
end
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure bgn(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 ajs:bim b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
 aaR:a≤l
 root:a≤L₀
 adu:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) h δ c <
  bip l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem bh7(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H=r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:bgn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   aag.aaQ a w z q₀ r₀ H.totalDegree (Raw.index H) (aag.afz r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈aag.afr φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
 have h₁:=bgo hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=aag.biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((aag.bhY H).trans hZ) hM.ajs.cap ((aag.bhX H).trans hQ) hM.ajs.joint l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inl hQ) hs bgw
  (aag.biw φ l a w z q₀ r₀) (aag.biv φ l a w z q₀ r₀)
  (fun _=>aag.bis) (fun t _=>hr t)
  (fun P hP=>aag.bir φ (afg le_rfl (fun _ h=>(bio.mp (bgv h)).1) (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
theorem bh6(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:bgn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   bgm.aaQ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
 have h₁:=bgo hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=bgm.biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((bgm.bhY H).trans hZ) hM.ajs.cap l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inr hp₀) hs bgw
  (bgm.biw φ l a w z) (bgm.biv φ l a w z)
  (fun _=>bgm.bis) (fun t _=>hr t)
  (fun P hP=>bgm.bir φ (afg le_rfl (fun _ h=>(aag.bio.mp (bio.mp (bgv h)).1).1) (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,bgm.bix φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
theorem bh8(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:bgn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤t₀∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=bgo hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=ahV hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width) l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs bgw
  (ahX φ l a w) (ahW φ l a w)
  (fun _=>ahU) (fun t _=>hr t)
  (fun P hP=>ahQ φ (bgt (afg le_rfl bgv (bgw hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.adH
end
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem bgq(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:bgn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   bev a w H.totalDegree (Raw.index H) (bet (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈bem φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤t₀∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=bgo hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=beE hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width) l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs bgw
  (beG φ l a w) (beF φ l a w)
  (fun _=>beD) (fun t _=>hr t)
  (fun P hP=>beB φ (bgt (afg le_rfl bgv (bgw hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.adH
end
end
section
section FacetCurve
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {θ x y z x' y' z' R R':ℚ}
def aar (c m n t:ℕ) (x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*890*t/((38*y+78*890*x)*z)+(890/2:ℚ)*t/(y*z))<c
theorem aar.interpolate (h:0≤θ) (h':θ≤1)
  (hx:0<x) (hx':0<x') (hy:0<y) (hy':0<y') (hz:0<z) (hz':0<z')
  (hR:0<R) (hR':0<R')
  (h₀:aar c m n t x y z R) (h₁:aar c m n t x' y' z' R'):
  aar c m n t (aax θ x x') (aax θ y y') (aax θ z z') (aax θ R R'):=by
 have hT:aax θ (38*y+78*890*x) (38*y'+78*890*x') =
   38*aax θ y y'+78*890*aax θ x x':=by unfold aax;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[aax.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*890*x by positivity)
  (show 0<38*y'+78*890*x' by positivity) hz hz' (show(0:ℚ)≤20*890*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(890/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,aax.add,aax.add,aax.add] at hs
 exact hs.trans_lt (aax.lt h h' h₀ h₁)
theorem abf (hi:0< i) (he:0<e) (hj:890*i<j)
  (h:aaA c (890*(m+n)) n (39*890*t*j) j (j-890*i) ((38*j+40*890*i)*e) j=true):
  aar c m n t i (j-890*i) e (j/890):=by
 have hs:=aaB ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*890*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(890:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold aar
 rw[show((890:ℚ)*(m+n))/(j*(j/890))=((m:ℚ)+n)/((j/890)*(j/890)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-890*i)+78*890*i=38*j+40*890*i by ring]
 field_simp
<;>ring
structure aaj (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut (a4T b u) (890*(both b u a w l+aaE b u l)) (aaE b u l)
  (39*890*both b u a w l*47205) y (y-890*k) (38*y+40*890*k) (y/890)
 aau:aar (a4T b u) (both b u a w l) (aaE b u l)
  (both b u a w l*aaN u) k (y-890*k) e (y/890)
theorem aaj.interpolate (h:0≤θ) (h':θ≤1) (he:0<e)
  (h₀:aaj b u a w l e x y) (h₁:aaj b u a w l e x' y'):
  aaj b u a w l e (aax θ x x') (aax θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:aax θ (y/890) (y'/890)=aax θ y y'/890:=by unfold aax;ring
 have hD:aax θ (y-890*x) (y'-890*x')=aax θ y y'-890*aax θ x x':=by unfold aax;ring
 constructor
 · exact aax.pos h h' hx hx'
 · have hd:=aax.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(aax.mono h h' h₀.cap h₁.cap).trans_eq (aax.self ..)
 · have hZ:aax θ (38*y+40*890*x) (38*y'+40*890*x')=
     38*aax θ y y'+40*890*aax θ x x':=by unfold aax;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*890*x by positivity) (show 0<38*y'+40*890*x' by positivity) (by positivity) (by positivity) h₀.aaK h₁.aaK
   rwa[hZ,hY,hD] at hr
 · have hr:=aar.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.aau h₁.aau
   rwa[hY,hD,aax.self] at hr
def aaY (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=aaE b u l
 decide (0<k∧890*k<y∧y≤890*l) &&
  aaA (a4T b u) (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) y &&
  aaA (a4T b u) (890*(m+n)) n (39*890*(m*aaN u)*y) y (y-890*k) ((38*y+40*890*k)*e) y
theorem aa0 (he:0<e) (h:aaY b u a w l e k j=true):
  aaj b u a w l e k j:=by
 simp only[aaY,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*890*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,abf hk he ha h₁⟩
def aam (c m n k:ℕ) (μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.aa7 μ τ k*(τ-k))<c
theorem aa9 (hk:(0:ℚ)<k) (hp:890*k<y) (he:0<e)
  (hc:Cut c (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) (y/890))
  (hd:aar c m n (m*t) (k:ℚ) (y-890*k) e (y/890)):
  aam c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890):=by
 unfold Cut at hc
 have hpay:(((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)):=by
  push_cast
  ring
 rw[hpay] at hc
 unfold aar at hd
 unfold aam
 have hh:0<y:=by linarith
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/890-k=(y-890*k)/890:=by ring
 have hsmall:(890:ℚ)/max 47205 ((t:ℚ)*y/e)≤1/46:=by
  have hm:(47205:ℚ)≤ max 47205 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 rw[show(38:ℚ)*(y-890*k)+78*890*k=38*y+40*890*k by ring] at hd
 rw[Gauge.aa7,ite_eq_left hsmall,Gauge.aaD,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   push_cast
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   push_cast
   field_simp
  <;>ring
theorem aaj.slope (he:0<e) (h:aaj b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aam (a4T b u) (both b u a w l) (aaE b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,aa9 h.step h.above he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
open aaq
variable {μ τ:ℚ}
theorem aam.abe (hp:core b u) (hl:l<18000000) (hμ:0<μ) (hk₀:0<k) (hk:k<τ)
  (hh:aam (a4T b u) (both b u a w l) (aaE b u l) k μ τ):
  aaf.aa6 l k μ τ (agx b u a w) (agx b u (b-1) (u-2)) ≤
   1000000*((a4T b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.aa7 μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.aa8 μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*agx b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*agx b u (b-1) (u-2)≤1000000*x*(aaE b u l:ℚ):=by
  unfold aaE aaw
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(aaE b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aao (b u a w l e q t r:ℕ):= ∃(k:ℕ) (y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧aaj b u a w l e k y
end aaa.aap
end
end FacetCurve
section FacetChain
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
theorem aaj.segment (he:0<e) (hi:i<j) (hx:x≤y) (hk:k≤j)
  (h₀:aaj b u a w l e i x) (h₁:aaj b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   aaj b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:aax θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold aax θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:aax θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold aax θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ aaj.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
def f8v (b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aaY b u a w l e j y &&
   f8v b u a w l e j y xs
theorem f8w (he:0<e) (hk:k≤u*w/(6*radius u))
  (h:f8v b u a w l e i x xs=true) (ho:aaj b u a w l e i x):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1∧aaj b u a w l e s z:=by
 induction xs generalizing i x with
 | nil=>
  rw[f8v,decide_eq_true_eq] at h
  exact⟨i,x,hk.trans h,by rw[march];linarith,ho⟩
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[f8v,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  · rename_i hkj
    exact aaj.segment he hi hx hkj ho (aa0 he hj)
  · exact ih hh (aa0 he hj)
theorem f8u (he:0<e) (hq:q≤u) (ht:t≤w)
  (h:f8v b u a w l e i x xs=true) (ho:aaY b u a w l e i x=true):
  aao b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=f8w he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (aa0 he ho)
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius u)]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
def f8x (b u a w l e i x:ℕ) (xs:List Node):=
 decide (aaI u≤a4T b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && aaY b u a w l e i x && f8v b u a w l e i x xs
end aaa.aap
end
end FacetChain
section MixedChain
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
def aa3 (b u a w l e i x j y:ℕ):=
 (aaX b u a w l e i x && aaX b u a w l e j y) ||
 (aaY b u a w l e i x && aaY b u a w l e j y)
def aaz (b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (aaX b u a w l e i x || aaY b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aa3 b u a w l e i x j y &&
   aaz b u a w l e j y xs
theorem aaV (he:0<e) (hk:k≤u*w/(6*radius u))
  (h:aaz b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (aai b u a w l e s z∨aaj b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[aaz,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (aaZ he) (aa0 he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[aaz,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[aa3,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=aai.segment he hi hx hkj (aaZ he h₀.1) (aaZ he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=aaj.segment he hi hx hkj (aa0 he h₁.1) (aa0 he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def Mixed (b u a w l e q t r:ℕ):=
 aan b u a w l e q t r∨aao b u a w l e q t r
theorem aat (he:0<e) (hq:q≤u) (ht:t≤w)
  (h:aaz b u a w l e i x xs=true):
  Mixed b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=aaV he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def aa1 (b u a w l e i x:ℕ) (xs:List Node):=
 decide (aaI u≤a4T b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && aaz b u a w l e i x xs
end aaa.aap
end
end MixedChain
end
section
section DoubleGuard
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
open aag
variable{Z₀ J M:ℕ}
theorem bnP(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈afr φ l a b Z₀ J M n)(i:ℕ):
  aOL φ (fun _=>1) (f.coeff i) (agW h f) a:=by
 apply ag6 hφ hh hf _ i
 refine agU.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(aab.ag5.mp hp).2 j
 have hv:abo (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(afB.mp (afD.mp hP x hx)).1
 exact⟨P,hv,hv,he⟩
theorem fRF(hp:h∈afr φ r a b Z₀ J M (n+1)):
  agT E h≤ag9 φ (aag.rate M) (aag.rate M) n n:=by
 refine agU.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(aab.ag5.mp hp).2 i
 have hv:abo (aag.rate M) n P:=fun x hx=>
  Nat.le_of_lt_succ (afB.mp (afD.mp hP x hx)).2.2.2.2
 exact⟨P,hv,hv,he⟩
theorem aff[CharP Φ p](hp:aab.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ l)(hu:6*n<6*l*(k+1))
  (hh:h≠0)(hr:h∈afr φ r a b Z₀ J M (n+1))
  (hM:M=2∨M=3)(hW:afz M H=2*M):agQ E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 refine agV hp hφ hn hd hv (bnP hφ hh hf hr i) (agX hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have h₂:aag.rate M 2=2:=by rcases hM with rfl|rfl<;>decide
 have h₃:aag.rate M 3=M:=by rcases hM with rfl|rfl<;>decide
 have hc:Cut φ 2 (aag.rate M) (2*M):=
  ag4 (by decide) (by omega) (by omega) (abk.agR.agS.mp hW.le)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.ahg hφ (ag6 hφ hh hf (fRF hr) i) (ahd hx hi)
 rw[h₂,h₃,mul_comm _ (2*M)] at hw
 have he:=Nat.le_of_mul_le_mul_left hw (by omega)
 have:=(Nat.mul_le_mul_left (6*l) hk).trans (show 6*l*agW h f≤6*n by
  rw[mul_assoc];omega)
 exact hu.not_ge this
end aaa.Plane
end
end
end DoubleGuard
section BevelRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aag Biv aab adI
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀:ℕ}
variable{L δ i' h' k':ℕ}
structure bhB(a w z q₀:ℕ):Prop where
 cap:bgm.ajh a w z
 aaS:2*z+2≤q₀
 small:2*q₀≤w
 short:w≤2*q₀+z
def fRD(a w z q₀:ℕ):=
 biF a w z && decide (2*z+2≤q₀∧2*q₀≤w∧w≤2*q₀+z)
theorem fRE(h:fRD a w z q₀=true):bhB a w z q₀:=by
 simp only[fRD,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨biG h.1,h.2.1,h.2.2.1,h.2.2.2⟩
def fRC(a w z q₀ r₀ b u t:ℕ):=
 aag.volume a w z q₀ r₀ 0 t-aag.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t
def fRG(f:ℕ→ℕ)(w u q r i x:ℕ):List Node→ℕ
 | []=>adI.loop (fun n=>f (r+n)*x) (w+1-r)
 | ⟨j,y⟩ :: xs=>
  let s:=max r (stop w u q j)
  adI.loop (fun n=>
   let t:=r+n
   f t*(x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
   fRG f w u q s j y xs
theorem fRH(f:ℕ→ℕ)(hq:0<q)(hr:r≤w+1)(i x:ℕ)(xs:List Node):
  fRG f w u q r i x xs =
   ∑t∈Ico r (w+1),f t*bdr u q i x xs t:=by
 induction xs generalizing r i x with
 | nil=>
  rw[fRG,adI.loop_eq,sum_Ico_eq_sum_range]
  rfl
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  have hi:r≤max r (stop w u q j):=le_max_left _ _
  have he:stop w u q j≤w+1:=min_le_left ..
  have hs:max r (stop w u q j)≤w+1:=max_le hr he
  rw[fRG,←sum_Ico_consecutive _ hi hs,ih hs,adI.loop_eq]
  refine congrArg₂ (·+·) ?_ ?_
  · rw[sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn=> ?_
    have ht:r+n<stop w u q j:=by rw[mem_range] at hn;omega
    rw[bdr,march,ite_eq_left ((a5w hq (ht.trans_le he)).mp ht)]
  · refine sum_congr rfl fun t ht=> ?_
    obtain⟨hb,ht⟩:=mem_Ico.mp ht
    have hj:=(le_max_right r (stop w u q j)).trans hb
    simp only[bdr,march,ite_eq_right (mt (a5w hq ht).mpr (not_lt.mpr hj))]
end aaa.aap
end
end BevelRows
end
section
section BevelQuartic
/-! A quadrature rule on finite progressions, with no polynomial extrapolation
assumptions outside the interval being summed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def Cubic(n:ℕ)(f:ℕ→ℤ):Prop:=
 ∃A B C D:ℤ, ∀k<n,f k=A+B*(k:ℤ)+C*(k:ℤ)^2+D*(k:ℤ)^3
theorem Cubic.zero{f:ℕ→ℤ}(h:∀k<n,f k=0):Cubic n f:=by
 exact⟨0,0,0,0,fun k hk=>by rw[h k hk];ring⟩
theorem Cubic.sub{f g:ℕ→ℤ}(hf:Cubic n f)(hg:Cubic n g):
  Cubic n (fun k=>f k-g k):=by
 obtain⟨a,b,c,d,hf⟩:=hf
 obtain⟨e,h,i,j,hg⟩:=hg
 exact⟨a-e,b-h,c-i,d-j,fun k hk=>by dsimp only;rw[hf k hk,hg k hk];ring⟩
def blP(n a b c d e:ℤ):=
 120*n*a+60*n*(n-1)*(b-a)+20*n*(n-1)*(n-2)*(c-2*b+a) +
  5*n*(n-1)*(n-2)*(n-3)*(d-3*c+3*b-a) +
  n*(n-1)*(n-2)*(n-3)*(n-4)*(e-4*d+6*c-4*b+a)
theorem blQ(a b c d e:ℤ)(n:ℕ):
  let f:=fun k:ℕ=>a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4
  120*(∑k∈range n,f k)=blP n (f 0) (f 1) (f 2) (f 3) (f 4):=by
 dsimp only
 induction n with
 | zero=>simp[blP]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold blP
  push_cast
  ring
def blR(f:ℕ→ℤ)(n:ℕ):=
 blP n (f 0) (f 1) (f 2) (f 3) (f 4)
theorem blS{f:ℕ→ℤ}(hf:Cubic n f)(x y:ℤ):
  120*(∑k∈range n,f k*(x+y*(k:ℤ))) =
   blR (fun k=>f k*(x+y*(k:ℤ))) n:=by
 by_cases h:n≤4
 · interval_cases n<;>simp only[sum_range_succ,sum_range_zero,blR,blP]<;>push_cast<;>ring
 obtain⟨a,b,c,d,hf⟩:=hf
 let g:=fun k:ℕ=>a*x+(a*y+b*x)*(k:ℤ)+(b*y+c*x)*(k:ℤ)^2+(c*y+d*x)*(k:ℤ)^3+(d*y)*(k:ℤ)^4
 have he (k:ℕ) (hk:k<n):f k*(x+y*(k:ℤ))=g k:=by
  rw[hf k hk]
  unfold g
  ring
 rw[sum_congr rfl (fun k hk=>he k (mem_range.mp hk))]
 unfold blR
 dsimp only
 rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)]
 exact blQ _ _ _ _ _ n
def many(n h r:ℕ):=(n+h-1-r)/h
theorem adG(hh:0<h)(hr:r<h):
  k<many n h r↔r+h*k<n:=by
 unfold many
 rw[←Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul,Nat.mul_comm k]
 omega
theorem blT(f:ℕ→ℤ)(hh:0<h)(n:ℕ):
  (∑k∈range n,f k) =
   ∑r∈range h,∑k∈range (many n h r),f (r+h*k):=by
 rw[sum_sigma']
 symm
 refine sum_bij (fun z _=>z.1+h*z.2) ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨r,k⟩ hk
   rw[mem_sigma,mem_range,mem_range] at hk
   exact mem_range.mpr ((adG hh hk.1).mp hk.2)
 · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj he
   simp only[mem_sigma,mem_range] at hk hj
   change r+h*k=s+h*j at he
   have hs:=congrArg (·%h) he
   rw[Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk.1,
    Nat.mod_eq_of_lt hj.1] at hs
   subst s
   exact congrArg (Sigma.mk r) (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
 · intro k hk
   have hr:k%h<h:=Nat.mod_lt _ hh
   have he:=Nat.mod_add_div k h
   refine⟨⟨k%h,k/h⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_range.mpr ((adG hh hr).mpr ?_)⟩,he⟩
   rw[he]
   exact mem_range.mp hk
end aaa.aap
end
end BevelQuartic
section BevelGrid
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def Series(f:ℕ→ℤ)(h i j:ℕ):=
 ∀r<h,Cubic (many (j-i) h r) (fun k=>f (i+r+h*k))
theorem Series.sub{f g:ℕ→ℤ}(hf:Series f h i j)(hg:Series g h i j):
  Series (fun k=>f k-g k) h i j:=fun r hr=>(hf r hr).sub (hg r hr)
def blN(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | k+1=>blN f k+f k
theorem blO(f:ℕ→ℤ)(n:ℕ):blN f n= ∑k∈range n,f k:=by
 induction n with
 | zero=>simp[blN]
 | succ n ih=>rw[blN,ih,sum_range_succ]
def blL(f:ℕ→ℤ)(h i j:ℕ)(A B:ℤ):=
 blN (fun r=>
  blR (fun k=>let t:=i+r+h*k;f t*(A+B*t)) (many (j-i) h r)) h
theorem blM{f:ℕ→ℤ}(hh:0<h)(hf:Series f h i j)(A B:ℤ):
  120*(∑t∈Ico i j,f t*(A+B*t))=blL f h i j A B:=by
 rw[sum_Ico_eq_sum_range,blT _ hh,mul_sum,blL,blO]
 refine sum_congr rfl fun r hr=> ?_
 have he (k:ℕ):A+B*(↑(i+(r+h*k)):ℤ)=A+B*(↑(i+r):ℤ)+B*h*k:=by push_cast;ring
 have hv:=blS (hf r (mem_range.mp hr)) (A+B*(↑(i+r):ℤ)) (B*h)
 dsimp only at hv ⊢
 simp_rw [←add_assoc i r]
 simp_rw [←add_assoc i r] at he
 simp_rw [he]
 exact hv
def bhA(n:ℕ)(f:ℕ→ℕ):Prop:=
 ∃a b:ℤ, ∀k<n,(f k:ℤ)=a+b*k
theorem bhA.integrate{f g t:ℕ→ℕ}(hf:bhA n f)(hg:bhA n g)(ht:bhA n t):
  Cubic n (fun k=>aag.bew (f k) (g k) (t k)):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 let A:=6*c*a+9*c+7+3*e*a-e^2-3*e*c-3*a^2
 let B:=6*(c*b+d*a)+9*d+3*(e*b+x*a)-2*e*x-3*(e*d+x*c)-6*a*b
 let C:=6*d*b+3*x*b-x^2-3*x*d-3*b^2
 refine⟨e*A,x*A+e*B,x*B+e*C,x*C,fun k hk=> ?_⟩
 dsimp only[aag.bew,A,B,C]
 rw[hf k hk,hg k hk,ht k hk]
 ring
theorem bhA.triple{f g t:ℕ→ℕ}(hf:bhA n f)(hg:bhA n g)(ht:bhA n t):
  Cubic n (fun k=>3*(f k:ℤ)*g k*t k):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 refine⟨3*a*c*e,3*(b*c*e+a*d*e+a*c*x),3*(b*d*e+a*d*x+b*c*x),3*b*d*x,fun k hk=> ?_⟩
 dsimp only
 rw[hf k hk,hg k hk,ht k hk]
 ring
theorem Cubic.congr{f g:ℕ→ℤ}(hf:Cubic n f)(h:∀k<n,g k=f k):Cubic n g:=by
 obtain⟨a,b,c,d,hf⟩:=hf
 exact⟨a,b,c,d,fun k hk=>(h k hk).trans (hf k hk)⟩
end aaa.aap
end
end BevelGrid
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset Polynomial
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
variable{f g:ℕ→ℤ}
/-- A polynomial description is required only on the indicated finite progression. -/
def gcs(n d:ℕ)(f:ℕ→ℤ):Prop:=
 ∃P:Polynomial ℤ,P.natDegree≤d∧ ∀k<n,f k=P.eval (k:ℤ)
theorem fixed(x:ℤ):gcs n 0 (fun _=>x):=
 ⟨C x,by simp,fun k _=>by simp⟩
theorem bhA.fits{v:ℕ→ℕ}(hv:bhA n v):
  gcs n 1 (fun i=>(v i:ℤ)):=by
 obtain⟨a,b,hv⟩:=hv
 refine⟨C a+C b*Polynomial.X,(natDegree_add_le _ _).trans (max_le (by simp)
  (natDegree_mul_le.trans (by simp))),fun i hi=> ?_⟩
 dsimp only;simp only[hv i hi,eval_add,eval_mul,eval_C,eval_X]
theorem gcs.add(h:gcs n a f)(j:gcs n b g):gcs n (max a b) (fun i=>f i+g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_add]⟩
theorem gcs.sub(h:gcs n a f)(j:gcs n b g):gcs n (max a b) (fun i=>f i-g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p-q,(natDegree_sub_le _ _).trans (max_le_max hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_sub]⟩
theorem gcs.mul(h:gcs n a f)(j:gcs n b g):gcs n (a+b) (fun i=>f i*g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_mul]⟩
theorem gcs.sq(h:gcs n a f):gcs n (a+a) (fun i=>f i^2):=by
 simpa only[pow_two] using h.mul h
theorem gcs.congr(h:gcs n a f)(he:∀k<n,g k=f k):gcs n a g:=by
 obtain⟨p,hp,ep⟩:=h
 exact⟨p,hp,fun k hk=>(he k hk).trans (ep k hk)⟩
theorem gcs.cubic(h:gcs n 3 f):Cubic n f:=by
 obtain⟨p,hp,ep⟩:=h
 refine⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,fun k hk=> ?_⟩
 rw[ep k hk,eval_eq_sum_range' (show p.natDegree<4 from Nat.lt_succ_of_le hp)]
 simp[sum_range_succ]
def npm(n a b c d e f:ℤ):=
 6*blP n a b c d e +
  n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)*(f-5*e+10*d-10*c+5*b-a)
def npn(f:ℕ→ℤ)(n:ℕ):=
 npm n (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
theorem hMW(a b c d e x:ℤ)(n:ℕ):
  let g:=fun k:ℕ=>a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4+x*(k:ℤ)^5
  720*(∑k∈range n,g k)=npn g n:=by
 dsimp only
 induction n with
 | zero=>simp[npn,npm,blP]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold npn npm blP
  push_cast
  ring
theorem npo(hf:gcs n 5 f):
  720*(∑k∈range n,f k)=npn f n:=by
 by_cases h:n≤5
 · interval_cases n<;>simp only[sum_range_succ,sum_range_zero,npn,npm,blP]<;>push_cast<;>ring
 obtain⟨p,hp,ep⟩:=hf
 let g:=fun k:ℕ=>p.coeff 0+p.coeff 1*(k:ℤ)+p.coeff 2*(k:ℤ)^2+
  p.coeff 3*(k:ℤ)^3+p.coeff 4*(k:ℤ)^4+p.coeff 5*(k:ℤ)^5
 have he (k:ℕ) (hk:k<n):f k=g k:=by
  rw[ep k hk,eval_eq_sum_range' (show p.natDegree<6 from Nat.lt_succ_of_le hp)]
  simp[sum_range_succ,g]
 rw[sum_congr rfl (fun k hk=>he k (mem_range.mp hk))]
 unfold npn
 rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega),he 5 (by omega)]
 exact hMW _ _ _ _ _ _ n
def gct(f:ℕ→ℤ)(i j:ℕ):=
 blN (fun r=>npn (fun k=>f (i+r+2*k)) (many (j-i) 2 r)) 2
theorem gcu(h:∀r<2,gcs (many (j-i) 2 r) 5 (fun k=>f (i+r+2*k))):
  gct f i j=720*(∑t∈Ico i j,f t):=by
 rw[sum_Ico_eq_sum_range,blT _ (by decide:0<2),mul_sum,gct,blO]
 refine sum_congr rfl fun r hr=> ?_
 simp_rw [←add_assoc i r]
 exact(npo (h r (mem_range.mp hr))).symm
end aaa.aap
end
end
section
section BevelRate
/-! Charge each interval at the rational chord before taking the integer
part. The resulting overestimate is strictly less than one unit per
multiplicity. A branch boundary may cut a chord in several pieces. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
structure bl7 where
 eval:ℕ→ℤ
 abb:ℕ
 valid:ℕ→ℕ→Bool
 breaks:List ℕ
namespace bl7
variable{P:bl7}{g R:ℕ→ℕ}{A B:ℤ}{ks:List ℕ}
structure Sound(P:bl7) (g:ℕ→ℕ):Prop where
 pos:0<P.abb
 clear:∀t,P.eval t=6*(g t:ℤ)
 aAd:∀i j,P.valid i j=true→ Series P.eval P.abb i j
def leaf(P:bl7)(i j:ℕ)(A B:ℤ)(d:ℕ):=
 (blL P.eval P.abb i j A B).toNat/(720*d)
theorem bmd(h:P.Sound g)(hc:P.valid i j=true)(hd:0<d)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤P.leaf i j A B d:=by
 apply(Nat.le_div_iff_mul_le (by omega:0<720*d)).mpr
 apply Int.ofNat_le.mp
 rw[Int.toNat_of_nonneg]<;>rw[←blM h.pos (h.aAd i j hc)]
 · rw[Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum]
   refine sum_le_sum fun t ht'=> ?_
   rw[h.clear,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
   have hx:=mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α:=ℤ) (g t))
   linear_combination 720*hx
 · refine mul_nonneg (by decide) (sum_nonneg fun t ht'=> ?_)
   rw[h.clear]
   exact mul_nonneg (by positivity) ((by positivity:(0:ℤ)≤R t*(d:ℤ)).trans (ht t ht'))
def add:Option ℕ→Option ℕ→Option ℕ
 | some x,some y=>some (x+y)
 | _,_=>none
theorem add_some{p q:Option ℕ}(h:add p q=some c):
  ∃a b,p=some a∧q=some b∧c=a+b:=by
 cases p<;>cases q<;>simp[add] at *
 exact h.symm
def splitSum(P:bl7)(j:ℕ)(A B:ℤ)(d:ℕ):ℕ→ List ℕ→Option ℕ
 | i,[]=>if i=j then some 0 else if P.valid i j then some (P.leaf i j A B d) else none
 | i,k::ks=>
  if i=j then some 0 else
  if P.valid i j then some (P.leaf i j A B d) else
  if i<k∧k<j then
   if P.valid i k then (P.splitSum j A B d k ks).map (P.leaf i k A B d + ·) else none
  else P.splitSum j A B d i ks
theorem bme(h:P.Sound g)(hd:0<d)(hh:P.splitSum j A B d i ks=some c)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤c:=by
 induction ks generalizing i c with
 | nil=>
  rw[splitSum] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact bmd h ‹_› hd ht
  contradiction
 | cons k ks ih=>
  rw[splitSum] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact bmd h ‹_› hd ht
  split at hh
  · rename_i hv
    split at hh
    · rename_i hk
      obtain⟨b,hb,rfl⟩:=Option.map_eq_some_iff.mp hh
      rw[←sum_Ico_consecutive _ hv.1.le hv.2.le]
      refine add_le_add (bmd h hk hd ?_) (ih hb ?_) <;>
       intro t h₁<;>apply ht<;>rw[mem_Ico] at *<;>omega
    contradiction
  exact ih hh ht
end bl7
end aaa.aap
end
end BevelRate
section BevelMarch
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
namespace bl7
variable{P:bl7}{g R:ℕ→ℕ}{xs:List Node}
def bma(P:bl7)(s t x:ℕ):=P.splitSum t x 0 1 s P.breaks
theorem bmb(h:P.Sound g)(hh:P.bma s t x=some c):
  (∑k∈Ico s t,g k*x)≤c:=by
 refine bme h (by decide:0<1) hh (R:=fun _=>x) ?_
 intro k hk
 simp
def bl8(P:bl7)(s t i x j y:ℕ):=
 let a:=min t (max s i)
 let d:=j-i
 let b:=y-x
 add (P.bma s a x) (P.splitSum t ((x:ℤ)*d-(i:ℤ)*b) b d a P.breaks)
theorem bl9(h:P.Sound g)(hs:s≤t)(hi:i<j)
  (hh:P.bl8 s t i x j y=some c):
  (∑k∈Ico s t,g k*(x+(k-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s i)
 obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (bme h (by omega:0<j-i) hn ?_)
 · refine le_trans (le_of_eq ?_) (bmb h hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   try dsimp only[a] at hk
   simp[show k-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤k:=by dsimp only[a] at hk;omega
 have hb:(↑((k-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(k-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((k-i)*(y-x)) (j-i)
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add]
 linear_combination hb
def full(P:bl7)(w s i x:ℕ):List Node→Option ℕ
 | []=>P.bma s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (min (w+1) (j+1))
  if i<j then add (P.bl8 s r i x j y) (P.full w r j y xs) else none
theorem bmc(h:P.Sound g)(hs:s≤w+1)(hh:P.full w s i x xs=some c):
  (∑k∈Ico s (w+1),g k*march k i x xs)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[march]
  exact bmb h hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[full] at hh
  split at hh
  · rename_i hi
    let r:=max s (min (w+1) (j+1))
    obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (bl9 h ha hi hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      try dsimp only[r] at hk
      rw[march,ite_eq_left (by omega:k≤j)]
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    try dsimp only[r] at hk
    rw[march,ite_eq_right (by omega:¬k≤j)]
  contradiction
end bl7
end aaa.aap
end
end BevelMarch
end
section
section BevelGridTwo
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aag
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def bhD(a w z p v q t:ℕ):ℤ:=6*(aag.volume a w z p v q t:ℤ)
def bhM(w z p q i j:ℕ):=
 decide (j≤q∨q+2*p< i∨(q≤ i∧j≤q+2*p+1 ∧
  (j≤q+2*z+1∨(q+2*z≤ i∧j+z≤q+w+1)∨q+w≤ i+z)))
theorem bhO(ha:w≤a)(hq:q≤t)(hw:t≤q+w)(hp:t≤q+2*p)
  (he:(t-q)%2=0):
  bhD a w z p 2 q t=bew (w-(t-q):ℕ) (a-(t-q)/2:ℕ) (bhC w z (t-q)):=by
 have h:t-q≤w:=by omega
 rw[bhD,aag.volume,ite_eq_left hq,ite_eq_left rfl,←bhN ha,
  bhQ h he (by omega),families ha h he (by unfold bhC;omega)]
theorem bhP(ha:bhB a w z p)(hc:bhM w z p q i j=true):
  Series (bhD a w z p 2 q) 2 i j:=by
 have hw:=ha.cap.aTs
 have hz:=ha.cap.deep
 have hp:=ha.small
 intro r hr
 let n:=many (j-i) 2 r
 have aL8 (k:ℕ) (hk:k<n):i+r+2*k<j:=by
  have:=(adG (by decide:0<2) hr).mp hk
  omega
 rw[bhM,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,hs⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=aL8 k hk
   simp only[bhD,aag.volume,ite_eq_right (by omega:¬q≤ i+r+2*k),Nat.cast_zero,mul_zero]
 · refine Cubic.zero fun k hk=> ?_
   simp only[bhD,aag.volume,ite_eq_left (by omega:q≤ i+r+2*k),ite_true,bhR,
    show ¬ (i+r+2*k-q≤w∧(i+r+2*k-q)%2=0∧i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]
 by_cases he:(i+r-q)%2=0
 · let f:=fun k=>i+r+2*k-q
   have A:bhA n (fun k=>w-f k):=by
    refine⟨(w:ℤ)-↑(i+r-q),-2,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
   have B:bhA n (fun k=>a-f k/2):=by
    refine⟨(a:ℤ)-↑((i+r-q)/2),-1,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
   have C:bhA n (fun k=>bhC w z (f k)):=by
    rcases hs with h|⟨h,g⟩|h
    · refine⟨↑((i+r-q)/2+1),1,fun k hk=> ?_⟩
      have:=aL8 k hk
      dsimp only[f,bhC]
      omega
    · refine⟨↑(z+1),0,fun k hk=> ?_⟩
      have:=aL8 k hk
      dsimp only[f,bhC]
      omega
    · refine⟨(w:ℤ)-↑(i+r-q)+1,-2,fun k hk=> ?_⟩
      have:=aL8 k hk
      dsimp only[f,bhC]
      omega
   refine(A.integrate B C).congr fun k hk=> ?_
   have:=aL8 k hk
   exact bhO hw (by omega) (by omega) (by omega) (by omega)
 refine Cubic.zero fun k hk=> ?_
 simp only[bhD,aag.volume,ite_eq_left (by omega:q≤ i+r+2*k),ite_true,bhR,
  show ¬ (i+r+2*k-q≤w∧(i+r+2*k-q)%2=0∧i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]
end aaa.aap
end
end BevelGridTwo
section BevelGridThree
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aag
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
theorem bhL(ha:w≤a)(z p t:ℕ):
  2*bhS a w z p t=(w+1-t)*aag.length z p t*(2*a+1+aag.start p t+aag.length z p t-w):=by
 rw[←bhH ha,bhK]
 have hs:∀i<length z p t,
   2*(∑j∈range (w+1-t),(a+1-(j+bhF p t i+bhE p t i))) =
    (w+1-t)*(2*a+1+aag.start p t-w+1+2*i):=by
  intro i hi
  refine aag.a4V fun j hj=> ?_
  have h:=bhI hi
  have he:bhE p t i=aag.start p t+2*i:=rfl
  omega
 have he:
   2*(∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+bhF p t i+bhE p t i))) =
    (w+1-t)*length z p t*(2*a+1+aag.start p t+length z p t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>hs i (mem_range.mp hi)),←mul_sum,aag.a4Q,
   mul_assoc,show 2*a+1+aag.start p t-w+length z p t=2*a+1+aag.start p t+length z p t-w by omega]
 exact he
def bhG(w z p q i j:ℕ):=
 decide (j≤q∨q+w< i∨(q≤ i∧j≤q+w+1 ∧
  (j≤q+3*z+1∨(q+3*z≤ i∧j≤q+2*p+1)∨q+2*p≤ i)))
theorem bhJ(ha:bhB a w z p)(hc:bhG w z p q i j=true):
  Series (bhD a w z p 3 q) 6 i j:=by
 have hw:=ha.cap.aTs
 have hz:=ha.aaS
 have hp:=ha.short
 intro r hr
 let n:=many (j-i) 6 r
 have aL8 (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(adG (by decide:0<6) hr).mp hk
  omega
 rw[bhG,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,hs⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=aL8 k hk
   simp only[bhD,aag.volume,ite_eq_right (by omega:¬q≤ i+r+6*k),Nat.cast_zero,mul_zero]
 · refine Cubic.zero fun k hk=> ?_
   simp only[bhD,aag.volume,ite_eq_left (by omega:q≤ i+r+6*k),show ¬(3:ℕ)=2 by decide,
    ite_false,bhS,show w+1-(i+r+6*k-q)=0 by omega,zero_mul,Nat.zero_div,Nat.cast_zero,mul_zero]
 let f:=fun k=>i+r+6*k-q
 have A:bhA n (fun k=>w+1-f k):=by
  refine⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk=> ?_⟩
  have:=aL8 k hk
  dsimp only[f]
  omega
 have L:bhA n (fun k=>aag.length z p (f k)):=by
  rcases hs with h|⟨h,g⟩|h
  · refine⟨↑(aag.length z p (i+r-q)),1,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f,aag.length,aag.start]
    omega
  · refine⟨↑(aag.length z p (i+r-q)),0,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f,aag.length,aag.start]
    omega
  · refine⟨↑(aag.length z p (i+r-q)),-3,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f,aag.length,aag.start]
    omega
 have S:bhA n (fun k=>aag.start p (f k)):=by
  by_cases h:j≤q+2*p+1
  · refine⟨↑((i+r-q)%2),0,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f,aag.start]
    omega
  refine⟨↑(i+r-q-2*p),6,fun k hk=> ?_⟩
  dsimp only[f,aag.start]
  omega
 have F:bhA n (fun k=>2*a+1+aag.start p (f k)+aag.length z p (f k)-w):=by
  obtain⟨s,t,hs⟩:=S
  obtain⟨l,m,hl⟩:=L
  refine⟨2*a+1+s+l-w,t+m,fun k hk=> ?_⟩
  dsimp only
  rw[Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
  push_cast
  ring
 refine(A.triple L F).congr fun k hk=> ?_
 dsimp only[bhD,f]
 rw[aag.volume,ite_eq_left (by omega:q≤ i+r+6*k),ite_eq_right (by decide:¬(3:ℕ)=2)]
 have he:=congrArg (fun m:ℕ=>(m:ℤ)) (bhL hw z p (i+r+6*k-q))
 simp only[Nat.cast_mul,Nat.cast_ofNat] at he
 linear_combination 3*he
end aaa.aap
end
end BevelGridThree
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
theorem ajj.times(h:ajj α β H i)(g:ajj α β G j):
  ajj α β (H*G) (i+j):=by
 constructor
 · rw[map_mul,pow_add]
   exact mul_dvd_mul h.divides g.divides
 · rw[h.cancel,show i+j+1-i=j+1 by omega]
   exact g.next
theorem aKn.bnB{μ:I→ℕ}{δ:ℕ}
  (hm:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H)
  (hg:aKm d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  ∃F∈awu k a w w d (ajr d (altitude d H) m e),
   ¬H∣F∧aKr (aSW ρ) (word ρ fam) (fun i=>m-e*μ i) H F:=by
 apply aKX (δ:=δ) (r₀:=fun i=>m-e*μ i)
 · intro i
   obtain⟨t,ht,hb⟩:=hm.high
   have hh:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
    hm.size hm.width (hμ i) hb (show m-e*μ i-μ i≤t by omega)
    (awu k a w w d (ajr d (altitude d H) m e)) aGw
   have hl:=hm.aKP (μ i) (hu i)
   rw[Nat.succ_mul,←Nat.sub_sub] at hl
   exact Nat.le_of_add_le_add_right (hh.trans hl)
 · rw[IRSProfile.card_index]
   exact hg
theorem bnA(h:Rich fam jets R H n)(g:Setup fam jets)
  (hc:IsRelPrime H G)(hb:F∈box k a w w)
  (hs:Below H.totalDegree (Raw.index H)
   (a+G.totalDegree+H.totalDegree) (w+Raw.index G+Raw.index H) n)
  (hz:∀z∈fam.aaR,eval (state ((fam.g z).map ρ)) (H*G)=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G))≠0 →
   eval (state ((fam.g z).map ρ)) F=0):H∣F:=by
 by_contra hn
 have hg:G∈box k G.totalDegree (Raw.index G) (Raw.index G):=
  aF7.mpr ⟨le_rfl,le_rfl⟩
 have hn':¬ H∣F*G:=fun hd=>hn (hc.dvd_of_dvd_mul_right hd)
 refine hs.sound.not_ge (aTn h g (aGs hb hg) hn' ?_).le
 intro z h1 h2 h3
 rw[map_mul,mul_eq_zero]
 by_cases h4:eval (state ((fam.g z).map ρ)) G=0
 · exact Or.inr h4
 left
 apply hz _ h1
 · rw[map_mul,h2,zero_mul]
 · rw[pderiv_mul,map_add,map_mul,map_mul,h2,zero_mul]
   simpa using mul_ne_zero h3 h4
structure a4w(d b u n c v p:ℕ):Prop where
 left:Below b u (251+b) (109+u) n
 right:Below c v (251+c) (109+v) p
 abd:∀L:ℕ,d*(b+c)≤L→ L≤(b+c+(u+v))*178276 →
  ∃a w m e δ,aKn (b+c) (u+v) a w m e δ∧aKm d L (b+c) (u+v) a w m e δ ∧
   Below b u (a+c+b) (w+v+u) n∧Below c v (a+b+c) (w+u+v) p
theorem a4C(src:Source ρ fam R E)(h:Rich fam jets R H n)
  (g:Rich fam jets R G p)(hc:IsRelPrime (toE H) (toE G))
  (hs:a4w d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p)
  (hd:d≤131961)(hf:ajh fam d):False:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude d H
 · exact hs.left.sound.not_ge (aTt h src ht hd hf).le
 by_cases hv:(G.totalDegree+Raw.index G)*178276≤altitude d G
 · exact hs.right.sound.not_ge (aTt g src hv hd hf).le
 have h0:=h.prime.ne_zero
 have g0:=g.prime.ne_zero
 have hdg:=totalDegree_mul_of_isDomain h0 g0
 have hix:=aGc h0 g0
 have he:=aFy h0 g0 d
 have hge:=aFu d (mul_ne_zero h0 g0)
 rw[hdg] at hge
 obtain⟨a,w,m,e,δ,hm,hg,hs₁,hs₂⟩:=hs.abd _ hge (by omega)
 rw[←hdg,←hix] at hm hg
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 choose ν₀ hν using fun i=>aIG g.toAtom (aSW ρ i) (word ρ fam i)
 have hu (i:I):μ i+ν₀ i≤(H*G).totalDegree+Raw.index (H*G):=by
  have:=aHV h.toAtom (hμ i).divides
  have:=aHV g.toAtom (hν i).divides
  omega
 obtain⟨F,hF,hn,hr⟩:=hm.bnB (μ:=fun i=>μ i+ν₀ i)
  (fun i=>(hμ i).times (hν i)) hu hg
 have h0':F≠0:=fun he=>hn (he ▸ dvd_zero (H*G))
 obtain⟨x,hx⟩:=support_nonempty.mpr h0'
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 have hz:∀z∈fam.aaR,eval (state ((fam.g z).map ρ)) (H*G)=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G))≠0 →
   eval (state ((fam.g z).map ρ)) F=0:=by
  intro z hz h₁ h₂
  obtain⟨s,hs,ht⟩:=aTj ρ fam hz
  exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hf z hz))
   ht hs (fun i=>(hμ i).times (hν i)) hr h₁ h₂ hh
 have hc':IsRelPrime H G:=by
  apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  exact fun he=>(h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ he)
 obtain⟨q⟩:=src.table
 have ha:=bnA h q.toSetup hc' hb hs₁ hz
 have ht:=bnA g q.toSetup hc'.symm hb hs₂ (by rw[mul_comm G];exact hz)
 exact hn (hc'.mul_dvd ha ht)
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module MvPolynomial Raw
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
variable{π:ahJ k →ₗ[k] ahJ k}
variable{j:ℕ}{α β:k}
theorem bmq[CharP k 2130706433](h:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hH:j≤H.totalDegree+Raw.index H)(hp:ajj α β H j)(d n:ℕ):
  finrank k ((awu k a w w d n).map
   (aIr H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
  h.size h.width hp hb (show m-e*j-j≤t by omega)
  (awu k a w w d n) aGw
 have hl:=h.aKP j hH
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
variable[Fintype ι]
theorem bms[CharP k 2130706433](h:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hH:∀i,μ i≤H.totalDegree+Raw.index H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  aFJ a w w d n≤262144*δ+finrank k (aK5 pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n)
  (W:=aK5 pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine aKF.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=aIt.mp (hh i)
   exact⟨G,hg⟩)
 rw[aGy] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>bmq h (hH i) (hp i) d n
theorem bmr(hh:∀P:ahJ k,LC H*P∈aHD D a↔P∈aHD D a)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (aK5 pin msg μ H a w d n)+
    finrank k (aJO D l (a-H.totalDegree) (w-Raw.index H) a) ≤
   finrank k (aJO D l a w a)+finrank k (aKo pin msg μ H D π l a w d n):=by
 have hs:= @aKt k _ (ahJ k) _ _ (ahS k l a w) (aHD D a)
  (ahS k l (a-H.totalDegree) (w-Raw.index H)) (ahN l (aK5 pin msg μ H a w d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (aJT hD l a w a) (ahP (l:=l) (V:=aK5 pin msg μ H a w d n))
 have h₃:=h₂ (fun P hP=>hp P (afg le_rfl (aK7.trans aGw) hP))
 have h₄:=h₃ (fun P hP=>aba (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
 have h₅:=h₄ hh
 rw[←ahO]
 exact h₅
variable[CharP k 2130706433]
theorem bmt(hh:∀i,μ i≤H.totalDegree+Raw.index H)
  (hcan:∀P:ahJ k,LC H*P∈aHD D a↔P∈aHD D a)(hD:0<D.natDegree)
  (ha:w≤a)(hw:w-Raw.index H≤a-H.totalDegree)(hl:a≤l)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:aDc l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   amv l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (aKo pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=aGm a w (131071+h) (n+h*a)
 have h₂:=aK8 hn (w-u) h
 have h₃:=aEI hD ha le_rfl hl
 have h₄:=aEI hD hw (Nat.sub_le _ _) hl
 have h₅:=bms hM hh hf hc (131071+h) (n+h*a)
 have h₆:=bmr hcan hD hM.size hM.width hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aKV (l+1) a n L h δ c _ _ _ _ _ _ (aHc a w) (aHc (a-b) (w-u))
  (aFP a w) (aFP (a-b) (w-u)) (aFV a w) (aFV (a-b) (w-u))
  (aGP a w) (aGP (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg
theorem bmu(hh:∀i,μ i≤H.totalDegree+Raw.index H)
  (hcan:∀P:ahJ k,LC H*P∈aHD D a↔P∈aHD D a)(hD:0<D.natDegree)
  (ha:w≤a)(hw:w-Raw.index H≤a-H.totalDegree)(hl:a≤l)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hn:Raw.altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:aDc l a w H.totalDegree (Raw.index H) n D.natDegree δ 0 <
   amv l a w H.totalDegree (Raw.index H) n (Raw.altitude (131071+D.natDegree) H) D.natDegree):
  ∃P∈aKo pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (n+D.natDegree*a), ¬LC H∣P:=by
 let V:=aKo pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree) (n+D.natDegree*a)
 have h:=bmt hh hcan hD ha hw hl hp hf hc hM hn hg
 rw[Nat.mul_zero,zero_add] at h
 by_contra! hp
 have hs:=aKO (V:=V) (H:=H) (r:=0) ajl (fun P hP=>hp P hP.1)
 rw[aKN ajl] at hs
 exact h.not_ge hs
theorem bmp(hH:Raw.Atom R H)(hG:Raw.Atom R G)(hD:D≠0)(P:ahJ k):
  LC (H*G)*P∈aHD D a↔P∈aHD D a:=by
 rw[map_mul,mul_assoc,aJQ hH hD,aJQ hG hD]
theorem bmo(hh:H≠0)(hg:G≠0)
  (ha:H.totalDegree+G.totalDegree≤a)(hw:Raw.index H+Raw.index G≤w)
  (hP:P∈aKo pin msg μ (H*G) D π l a w d n):
  P∈aKo pin msg μ H D π l a w d n:=by
 obtain⟨hb,Q,hq,he⟩:=aKC.mp hP
 refine aKC.mpr ⟨afg le_rfl ?_ hb,LC G*Q,?_,?_⟩
 · intro F hF
   obtain⟨h₁,h₂⟩:=aKF.mp hF
   refine aKF.mpr ⟨h₁,fun i=> ?_⟩
   obtain⟨W,hW⟩:=h₂ i
   exact⟨G*W,by rw[←mul_assoc];exact hW⟩
 · rw[totalDegree_mul_of_isDomain hh hg,Raw.aGc hh hg,←Nat.sub_sub,←Nat.sub_sub] at hq
   exact aba (H:=G) (aF7.mpr ⟨le_rfl,le_rfl⟩) (by omega) (by omega) hq
 · rwa[←mul_assoc,←map_mul]
end aaa.aab
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem bnC(hl:Lift P Z₀ (akH pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e):
  (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x=0:=by
 by_contra he
 have ht:=aMq hl.depth hx
  (hl.aLP ctx.degree ctx.aL8 (by rw[akI,ctx.count])) hhp z i he
 have hg:=aLQ hp z i
 have hv:=aL4 hl.depth hx hc hr (aLE hz _ _ _ _) hp i
 have hu (j) (hj:j∈J):aGn (pin j)^(m-e*(μ j+η j)) ∣
   (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact aMp hl.depth hx
   (aLD (ctx.akt j hj) (ctx.zero j hj) (aLV hj) A Q) hG
 let ϑ:=δ+(t-∑i∈J,η i)
 have hx₀:(∑i∈J,(μ i+η i))+ϑ=altitude d H+t+γ:=by
  have hh:=ctx.mass
  rw[sum_add_distrib]
  unfold ϑ
  omega
 have hh:=Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
 have hv':=Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
 exact aMb _ _ _ _ _ _ _ _ _ _ hx₀ hb
  (aLp J (fun i=>μ i+η i) e m)
  (aMt hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂
theorem bnD(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  ajV φ.toRingHom (point E P) (j+1) (toE (aHC z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.bnC hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem bnE(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 exact ctx.bnD hz hφ hh he hd hz' hs hc hr hp hhp hm hb h₁ h₂
end Hit
end aaa.aeV
end
end
section
section PairMotion
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem j88(hl:Lift P Z₀ (akH pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e):
  (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x=0:=by
 by_contra he
 have hs₁:T∈ank H l a w d b r:=by
  refine⟨1,one_ne_zero,?_⟩
  rw[map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add]
  exact aKD.mpr ⟨T,ajl hp,by rw[sub_self];exact dvd_zero _⟩
 have ht:=aMq hl.depth hx
  (hl.aLP ctx.degree ctx.aL8 (by rw[akI,ctx.count])) hs₁ z i he
 have hg:=aLQ hp z i
 have hv:=aL4 hl.depth hx hc hr (aLE hz _ _ _ _) hp i
 have hu (j) (hj:j∈J):aGn (pin j)^(m-e*(μ j+η j)) ∣
   (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact aMp hl.depth hx
   (aLD (ctx.akt j hj) (ctx.zero j hj) (aLV hj) A Q) hG
 let ϑ:=δ+(t-∑i∈J,η i)
 have hx₀:(∑i∈J,(μ i+η i))+ϑ=altitude d H+t+γ:=by
  have hh:=ctx.mass
  rw[sum_add_distrib]
  unfold ϑ
  omega
 have hh:=Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
 have hv':=Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
 exact aMb _ _ _ _ _ _ _ _ _ _ hx₀ hb
  (aLp J (fun i=>μ i+η i) e m)
  (aMt hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂
theorem j89(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  ajV φ.toRingHom (point E P) (j+1) (toE (aHC z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.j88 hl hd hz' hs hc hr hp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem j9a(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 exact ctx.j89 hz hφ hh he hd hz' hs hc hr hp hm hb h₁ h₂
end Hit
end aaa.aeV
end
end PairMotion
section PairStair
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
theorem aS6[Module.Finite k V](hz:faithful H E z)(hv:V≤aGB k l a w d n)
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
  (hV:∀P∈V,z P∈cap (w+1))
  (hg: ∑t∈range (w+1),μ t*bdr t≤c)
  (hx:∀t≤w,∀y∈aKz E z (axa V H l a w d n (bdr t)),y∈cap (t+1)→y=0):
  finrank k V≤(l+1)*c+finrank k (axa V H l a w d n (bdr w)) ∧
   ∀P∈axa V H l a w d n (bdr w),LC H∣P:=by
 have hr:∀t≤w,Disjoint (aKz E z (axa V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈axa V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>aLq hz (hx w le_rfl _ (aKv hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*μ t) bdr r≤(l+1)*c:=by
  apply(aKu ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have ht:=aKJ (V:=V) hz (fun r (_:r<bdr w)=>aKB h₀ hc hf hm hV hr r)
 rw[aKN hv] at ht
 exact⟨ht.trans (Nat.add_le_add_right hh _),hs⟩
theorem j9b[Module.Finite k V]{U W:Submodule k (ahJ k)}
  (hv:V≤aGB k l a w d n)(hu:U≤V)(hw:W≤U)
  (ht:IsRelPrime H G)
  (hx:finrank k V≤(l+1)*c+finrank k U∧ ∀P∈U,LC H∣P)
  (hy:finrank k U≤(l+1)*e+finrank k W∧ ∀P∈W,LC G∣P):
  finrank k V≤(l+1)*(c+e)+(l+1)*aFJ (a-(H*G).totalDegree) (w-Raw.index (H*G))
   (w-Raw.index (H*G)) d (n-Raw.altitude d (H*G)):=by
 have hz:∀P∈axa W (H*G) l a w d n 0,LC (H*G)∣P:=by
  intro P hP
  rw[Polynomial.C_dvd_iff_dvd_coeff]
  exact fun i=>ht.mul_dvd ((Polynomial.C_dvd_iff_dvd_coeff H P).mp (hx.2 P (hw hP.1)) i)
   ((Polynomial.C_dvd_iff_dvd_coeff G P).mp (hy.2 P hP.1) i)
 have he:=hw.trans (hu.trans hv)
 have hb:=aKO he hz
 rw[aKN he] at hb
 rw[Nat.mul_add,add_assoc]
 exact hx.1.trans (Nat.add_le_add_left (hy.1.trans (Nat.add_le_add_left hb _)) _)
end aaa.aab
end
end PairStair
end
section
section PairTrace
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable{G:ahI k}{η:I→ℕ}{V:Submodule k (ahJ k)}
def ajR(H G:MvPolynomial Coord E)(J:K→ Coord→E)(Z₀:Finset K):=
 (aeZ H J Z₀).filter fun z=>eval (J z) G≠0
theorem Trace.aS6(τ:Trace ρ fam D S)(hu:Raw.index H≤8)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,ajj (aSW ρ i) (word ρ fam i) G (η i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=ajr (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r))
  (hz:z∈ajR (toE H) (toE G) jets (akt fam jets H))
  (h₁:47205*j+D.natDegree*i≤r)(h₂:aaN (Raw.index H)*j≤e):
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hz₀,hg⟩:=mem_filter.mp hz
 obtain⟨hz',hr⟩:=mem_filter.mp hz₀
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (aK2.mp hv) (mt aK2.mpr hr)
 have hε:aaN (Raw.index H)=1∧Raw.index H≤5∨aaN (Raw.index H)=2:=by
  unfold aaN
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (aJv (aSW ρ) J) τ.nonzero
 have hm:(∑i∈J,η i)≤altitude (131071+D.natDegree) G:=by
  refine(aLh (aTl ρ) (mt aK2.mpr hg)
   (μ:=η) (J:=J) ?_).trans (aKZ ctx.degree G)
  exact fun i hi=>aK1 (ctx.akt i hi) (hη i).divides
 have he:b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
   (178276-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold ajr
  have:=ha.fee
  omega
 apply(show aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r) ≤
  aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 exact ctx.bnE hne hzero hu hε τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end aaa.aap
end
end PairTrace
section PairSample
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{G:MvPolynomial Coord E}
def fET(b u c v n p:ℕ):=
 720*(1000000*(p+4))+aaq.fee b u b u+aaq.fee b u c v≤720*n
instance:Decidable (fET b u₁ c a n p):=by unfold fET;infer_instance
theorem j9X(hh:Full family J H b u₁ I₀)(g:Setup family J)
  (hf:G∈flat.frame E c a)(hn:¬ H∣G)
  (ha:fET b u₁ c a n p)(hi:n<I₀.card):
  1000000*((p:ℚ)+4)<(ajR H G J I₀).card:=by
 have hs:=hh.singular g
 let T:=(aeZ H J I₀).filter fun z=>eval (J z) G=0
 have ht:(T.card:ℚ)≤ slice b u₁ c a:=by
  rcases T.eq_empty_or_nonempty with h|h
  · rw[h,card_empty,Nat.cast_zero]
    exact aFh hh.low hh.small c a
  have sub:T⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
  exact(hh.restrict sub h).intersection g hf hn (fun z hz=>(mem_filter.mp hz).2)
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (aeZ H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have hd:(T.card:ℚ)+(ajR H G J I₀).card=(aeZ H J I₀).card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=aeZ H J I₀)
   (fun z=>eval (J z) G=0)
 have hq:720*(1000000*((p:ℚ)+4))+(aaq.fee b u₁ b u₁:ℚ)+
   aaq.fee b u₁ c a≤720*(n:ℚ):=by unfold fET at ha;exact_mod_cast ha
 rw[ae4,ae4] at hq
 unfold aeP.discard at hs
 linarith only[hs,ht,hc,hd,hq,(Nat.cast_lt.mpr hi:(n:ℚ)<I₀.card)]
def j9p(b u:ℕ):=if u=5 then max 4 (b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def igL(_b u:ℕ):=3≤u∧u≤8
instance:Decidable (igL b u₁):=by unfold igL;infer_instance
theorem igL.aay(hp:igL b u₁):
  3≤u₁∧0<vertical u₁∧vertical u₁<j9p b u₁ ∧
  b-1≤j9p b u₁∧u₁-3+1≤vertical u₁ ∧
   (u₁≠5→2*(b-1)≤j9p b u₁∧2*(u₁-3)+1≤vertical u₁):=by
 unfold igL at hp
 unfold j9p vertical
 split<;>omega
def j9s(b u a w:ℕ):ℚ:=
 117765^2*aae.mixed (j9p b u) (vertical u) b u a w
theorem Tile.j90(hx:Tile B₁ (j9p b u₁) (vertical u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ (117765^2) a w=j9s b u₁ a w:=by
 unfold ticket aaa.aeP.charge j9s
 rw[hx.x,hx.y]
 unfold aae.mixed
 push_cast
 ring
theorem j9Z(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:igL b u₁)(hx:Tile B₁ (j9p b u₁) (vertical u₁))
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.aeS H I₀ J (fun _=>1) ((117765:ℚ)^2/6^2) (117765/6):=by
 obtain⟨_,_,_,hs,_,hg⟩:=hp.aay
 have hm:=h.model hx.toRoom
 by_cases hu:u₁=5
 · subst u₁
   obtain⟨ha,hb⟩:=a5e hm g hx hs h.inside h.afN he
   refine⟨h.prime,hx.toStandard,?_,?_,hb,ha,by positivity,by positivity⟩
   · intro z hz
     rw[afF,aeval_eq_eval];exact h.afN z hz
   · simpa using card_pos.mpr h.nonempty
 obtain⟨h₃,h₄⟩:=hg hu
 have hB:aB3 B₁ H b u₁ (j9p b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.aj4] at hj
 exact hB.unit g.afn (by decide) hj h.afN h.nonempty
theorem j9W(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:1000000*((p:ℚ)+4)<I₀.card)(hp:igL b u₁)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*1*(k+1))
  (hslant:∀z∈I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((p:ℚ)+4)<aa6 l k μ τ (j9s b u₁ a w)
   (j9s b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨hu₀,hv₀,hs,_,_,_⟩:=hp.aay
 obtain⟨B,hB⟩:=afH hv₀ hs
 have hT:=j9Z hh g hp hB he
 obtain⟨v,hSet⟩:=afa (A₀:=((117765:ℚ)^2)) (l₀:=6) hφ hf
  (hh.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 have hv:=Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.j90,hB.j90] at hsum
 exact lt_of_lt_of_le hn hsum
end aaa.aap
end
end PairSample
end
section
section PairPrefix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aab Biv adI aae abk.Geometry abk.agR
open scoped Classical
variable{a b p q c d e i j k l m n r s t u v w x y:ℕ}
theorem j9z(ha:w≤a)(t:ℕ):
  2*vol a w t=(w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
 rw[←volume ha,tail_sum,mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),
  ←mul_sum,a4Q,mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
theorem j9v(ha:w≤a)(hj:j+1≤w)(ht:t≤j+1):
  2*vol a w t+(w-(j+1))*(vol (a-1) j t+vol (a-(w-(j+1))) j t) =
  2*vol (a-(w-(j+1))) (j+1) t+
   (w-(j+1))*(vol a (j+1) t+vol (a-(w-(j+1))+1) (j+1) t):=by
 let d:=w-(j+1)
 let x:=a-d
 let y:=x-j
 let z:=j+1-t
 have hx:j+1≤x:=by unfold x d;omega
 have hw:w=j+1+d:=by unfold d;omega
 have ha':a=x+d:=by unfold x d;omega
 change 2*vol a w t+d*(vol (a-1) j t+vol x j t) =
  2*vol x (j+1) t+d*(vol a (j+1) t+vol (x+1) (j+1) t)
 apply Nat.eq_of_mul_eq_mul_left (by decide:0<2)
 rw[mul_add,←mul_assoc,mul_comm 2 2,mul_assoc,j9z ha,
  mul_left_comm 2 d,mul_add 2 (vol _ _ _),j9z (by omega),j9z (by omega),
  mul_add 2,j9z (by omega),mul_left_comm 2 d,
  mul_add 2 (vol _ _ _),j9z (by omega),j9z (by omega)]
 rw[show w+1-t=z+d+1 by unfold z;omega,
  show j+1+1-t=z+1 by unfold z;omega,
  show j+1-t=z by rfl,
  show 2*a+1+t%2+num t-w=x+y+d+t%2+num t by unfold y;omega,
  show 2*(a-1)+1+t%2+num t-j=x+y+2*d-1+t%2+num t by unfold y;omega,
  show 2*x+1+t%2+num t-j=x+y+1+t%2+num t by unfold y;omega,
  show 2*x+1+t%2+num t-(j+1)=x+y+t%2+num t by unfold y;omega,
  show 2*a+1+t%2+num t-(j+1)=x+y+2*d+t%2+num t by unfold y;omega,
  show 2*(x+1)+1+t%2+num t-(j+1)=x+y+2+t%2+num t by unfold y;omega,
  show x+y+2*d-1=x+(y-1)+2*d by unfold y;omega]
 generalize hy:y-1=i
 have he:y=i+1:=by unfold y at *;omega
 rw[he]
 ring
theorem j9y(ha:w≤a)(j:ℕ):
  (aha a w j).card= ∑t∈range j,vol a w t:=by
 induction j with
 | zero=>simp[aha]
 | succ j ih=>
  have h:=ahY a w 0 j
  rw[a5f,ite_eq_left (Nat.zero_le j),Nat.sub_zero,volume ha] at h
  rw[sum_range_succ,←ih]
  exact h
theorem aiO(ha:w≤a):(aha a w (w+1)).card=aiJ a w:=by
 rw[←aGo ha,aHc]
 refine congrArg Finset.card (filter_true_of_mem ?_)
 intro x hx
 rw[aen]
 rw[entry,ad8] at hx
 omega
theorem j9x(ha:w≤a)(hj:w≤j):
  (∑t∈range (j+1),vol a w t)=aiJ a w:=by
 rw[←j9y ha,←aiO ha]
 congr 1
 ext x
 rw[afA,afA,aen,ad8]
 omega
def aje(a w j:ℕ):=
 let d:=w-j
 (2*aiJ (a-d) j+d*(aiJ a j+aiJ (a-d+1) j)
  -d*(aiJ (a-1) (j-1)+aiJ (a-d) (j-1)))/2
theorem aic(ha:w≤a)(hj:j≤w)(hp:0<j):
  (aha a w (j+1)).card=aje a w j:=by
 cases j with
 | zero=>omega
 | succ j=>
  have h:=sum_congr (s₁:=range (j+1+1)) rfl
   (fun t ht=>j9v ha hj (Nat.le_of_lt_succ (mem_range.mp ht)))
  simp only[sum_add_distrib,←mul_sum] at h
  rw[j9x (by omega:j≤a-1) (by omega),
    j9x (by omega:j≤a-(w-(j+1))) (by omega),
    j9x (by omega:j+1≤a-(w-(j+1))) le_rfl,
    j9x (by omega:j+1≤a) le_rfl,
    j9x (by omega:j+1≤a-(w-(j+1))+1) le_rfl] at h
  rw[j9y ha,aje,Nat.succ_sub_one, ←h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
end aaa.aap
end
end PairPrefix
section PairTiers
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aab Biv adI aae abk.Geometry abk.agR
open scoped Classical
variable{a b p q c d e i j k l m n r s t u v w x y:ℕ}
variable{z:ℕ}
theorem row_sum(a w q j:ℕ):
  (∑t∈range j,(aab.row a w q t).card)=(aha a w (j-q)).card:=by
 induction j with
 | zero=>simp[aha]
 | succ j ih=>rw[sum_range_succ,ih,ahY]
theorem j9f(hf:∀t,(aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card)(j:ℕ):
  (∑t∈range j,increment a w b u q t) =
   (aha a w j).card-(aha (a-b) (w-u) (j-q)).card:=by
 have he:=sum_congr (s₁:=range j) rfl (fun t _=>
  show increment a w b u q t+(aab.row (a-b) (w-u) q t).card=(aab.row a w 0 t).card from
   Nat.sub_add_cancel (hf t))
 rw[sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
 omega
theorem j9w(a w:ℕ)(h:i≤ j):
  (aha a w i).card≤(aha a w j).card:=
 card_le_card (fun _ hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
  (mem_filter.mp hx).2 h⟩)
theorem j9d(hf:∀t,(aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:q≤u)(hu:u≤w):
  (∑t∈range (w+1),increment a w b u q t)≤aiJ a w-aiJ (a-b) (w-u):=by
 rw[j9f hf,aiO ha,←aiO hr]
 exact Nat.sub_le_sub_left (j9w _ _ (by omega)) _
def j9h(a w b u j:ℕ):=
 aje a w j-aje (a-b) (w-u) (j-3)
theorem j9e(hf:∀t,(aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(ht:4≤ j)(hj:j+u≤w)(hq:3≤q):
  j9h a w b u j≤(∑t∈range (j+1),increment a w b u q t):=by
 rw[j9f hf,j9h,←aic ha (by omega) (by omega),←aic hr (by omega) (by omega)]
 exact Nat.sub_le_sub_left (j9w _ _ (by omega)) _
theorem j9i(f:ℕ→ℕ)(hi:i≤w)(c:ℕ):
  (∑t∈range (w+1),f t*(if t≤ i then c else 0)) =
   (∑t∈range (i+1),f t)*c:=by
 have he:(range (w+1)).filter (fun t=>t≤ i)=range (i+1):=by
  ext t;simp only[mem_filter,mem_range];omega
 simp_rw [mul_ite,mul_zero]
 rw[←sum_filter,he,sum_mul]
structure aiH where
 cap:ℕ
 z:ℕ
 levels:List (ℕ×ℕ)
namespace aiH
def cost(h:aiH)(_a _w _b _u _i _j:ℕ):=h.cap
def stop(w u q k:ℕ):=min (w-u) ((6*k+5)/q)
def first(z:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::_=>p.2
def j9c(w u z q t:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::ps=>if t≤ stop w u q p.1 then p.2 else j9c w u z q t ps
def aQg(h:aiH)(w u q t:ℕ):=j9c w u h.z q t h.levels
def fui(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=stop w u q p.1
  (if q<s then (aje a w s-aje (a-b) (w-u) (s-q))*(first z ps-p.2)
   else 0)+fui a w b u z q ps
def valid(z:ℕ):List (ℕ×ℕ)→Bool
 | []=>true
 | p::ps=>decide (p.2≤first z ps) && valid z ps
theorem j9g{ps:List (ℕ×ℕ)}(hv:valid z ps):
  first z ps≤j9c w u z q t ps:=by
 induction ps with
 | nil=>exact le_rfl
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw[j9c,first]
  split
  · exact le_rfl
  exact hv.1.trans (ih hv.2)
theorem bg3{ps:List (ℕ×ℕ)}
  (hf:∀t,(aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:3≤q)(hu:q≤u)(huw:u≤w)
  (hv:valid z ps):
  (∑t∈range (w+1),increment a w b u q t*j9c w u z q t ps) +
   fui a w b u z q ps≤(aiJ a w-aiJ (a-b) (w-u))*z:=by
 induction ps with
 | nil=>
  simp only[fui,j9c,add_zero,←sum_mul]
  exact Nat.mul_le_mul_right _ (j9d hf ha hr hu huw)
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  let s:=stop w u q p.1
  have hs:s≤w-u:=min_le_left ..
  let g:=first z ps-p.2
  let f:=increment a w b u q
  have h₁:=sum_le_sum (s:=range (w+1)) (fun t _=>
   show f t*j9c w u z q t (p::ps)+f t*(if t≤s then g else 0) ≤
    f t*j9c w u z q t ps by
    rw[←mul_add,j9c]
    have ht:=j9g (w:=w) (u:=u) (t:=t) (q:=q) hv.2
    change f t*((if t≤s then p.2 else _)+_)≤_
    apply Nat.mul_le_mul_left
    unfold g
    split<;>omega)
  rw[sum_add_distrib,j9i f (by omega:s≤w)] at h₁
  have h₂:=ih hv.2
  rw[fui]
  unfold f g s at h₁
  split
  · rename_i h
    have he:aje a w s-aje (a-b) (w-u) (s-q) =
      ∑t∈range (s+1),increment a w b u q t:=by
     change q<s at h
     rw[j9f hf,←aic ha (by omega) (by omega),
      ←aic hr (by omega) (by omega),show s+1-q=s-q+1 by omega]
    unfold s at he
    rw[he]
    omega
  · omega
end aiH
end aaa.aap
end
end PairTiers
section PairBill
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
def j9n(b u a w:ℕ):ℕ:=
 let s:=j9p b u
 let t:=vertical u
 117765^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def j9j(b u a w:ℕ):ℕ:=(j9n b u a w+35999999)/36000000
def j9k(b u:ℕ):=j9j b u (b-1) (u-2)
theorem j9o(ht:vertical u₁≤j9p b u₁)(a w:ℕ):
  (j9n b u₁ a w:ℚ)=36*j9s b u₁ a w:=by
 have he:11*u₁*w*vertical u₁ ≤
   (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*j9p b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold j9n j9s
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
theorem j9t(hp:igL b u₁)(a w:ℕ):
  j9s b u₁ a w≤1000000*(j9j b u₁ a w:ℚ):=by
 have he:=j9o hp.aay.2.2.1.le a w
 have hh:(j9n b u₁ a w:ℚ)≤36000000*(j9j b u₁ a w:ℚ):=by
  exact_mod_cast (show j9n b u₁ a w≤36000000*j9j b u₁ a w by unfold j9j;omega)
 linarith only[he,hh]
variable{u:ℕ}
def j9l(b u a w l:ℕ):=2*l*j9j b u a w
def j9m(b u l:ℕ):=l*j9k b u
structure j9r(b u a w l e p:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut p (890*(j9l b u a w l+j9m b u l)) (j9m b u l)
  (39*890*j9l b u a w l*47205) y (y-890*k) (38*y+40*890*k) (y/890)
 aau:aar p (j9l b u a w l) (j9m b u l)
  (j9l b u a w l*aaN u) k (y-890*k) e (y/890)
def ihp(b u a w l e p k y:ℕ):=
 let m:=j9l b u a w l
 let n:=j9m b u l
 decide (0<k∧890*k<y∧y≤890*l) &&
  aaA p (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) y &&
  aaA p (890*(m+n)) n (39*890*(m*aaN u)*y) y (y-890*k) ((38*y+40*890*k)*e) y
theorem j9q(he:0<e)(h:ihp b u a w l e p k j=true):
  j9r b u a w l e p k j:=by
 simp only[ihp,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*890*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,abf hk he ha h₁⟩
theorem j9r.slope{y:ℚ}(he:0<e)(h:j9r b u a w l e p k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aam p (j9l b u a w l) (j9m b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,aa9 h.step h.above he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
theorem aam.j9u(hp:igL b u)(hl:l<4000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:aam p (j9l b u a w l) (j9m b u l) k μ τ):
  aaf.aa6 l k μ τ (j9s b u a w) (j9s b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.aa7 μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.aa8 μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*j9s b u a w≤1000000*(j9l b u a w l:ℚ):=by
  unfold j9l
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (j9t hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*j9s b u (b-1) (u-2)≤1000000*x*(j9m b u l:ℚ):=by
  unfold j9m j9k
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (j9t hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (j9m b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(j9l b u a w l:ℚ)+1000000*(τ+1)*(j9m b u l:ℚ))/(τ*τ) =
   1000000*(((j9l b u a w l:ℚ)+j9m b u l)/(τ*τ)+(j9m b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((j9l b u a w l:ℚ)+j9m b u l)/(τ*τ)+(j9m b u l:ℚ)/τ+(j9l b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
end aaa.aap
end
end PairBill
end
section
section PairReject
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:abn Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
open abk.Protocol
open aeP aae
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {family:Family} {J:K→ Coord→E} {I₀:Finset K} {ξ:K →+* E}
  {B₁:Box Coord} {u₀:E} {b₀ u₁:ℕ} {r₁:aeQ} {basis:family.Basis}
open aaq
variable {k₀:Type} [Field k₀] [Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable {u:ℕ}
def aiH.test (h:aiH) (b u a w l e p i j:ℕ):=
 decide (igL b u∧0<e∧4≤ i∧i≤ j∧j+u≤w∧w≤a∧w-u≤a-b ∧
  b*a<2130706433∧l<4000000∧aiH.valid h.z h.levels=true ∧
  aaq.check (fun q=>decide ((Biv.aiJ a w-Biv.aiJ (a-b) (w-u))*h.z ≤
   h.cap+aiH.fui a w b u h.z (q+3) h.levels)) (u-2)=true) &&
 ihp b u a w l e p (u*w/6) h.z &&
 h.levels.all (fun t=>ihp b u a w l e p t.1 t.2)
theorem aiH.node {o:aiH} (hp:o.test b u a w l e p i j=true)
  (hq:q≤u) (hq':3≤q) (hn:n≤w):
  ∃k:ℕ,q*n<6*1*(k+1)∧j9r b u a w l e p k (o.aQg w u q n):=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨_,he,_⟩,hz⟩,ht⟩:=hp
 unfold aQg
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  exact⟨_,by have:=Nat.mul_le_mul hq hn;omega,j9q he hz⟩
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true] at ht
  rw[j9c]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    exact⟨t.1,by omega,j9q he ht.1⟩
  exact ih ht.2
theorem aiH.aPM {o:aiH} (hh:Full family J H b u I₀) (g:Concrete k₀ family J)
  (hp:o.test b u a w l e p i j=true)
  (hn:1000000*((p:ℚ)+4)<I₀.card)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hφ:aab.principal φ H) (hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀) (hroof:h∈aab.afq φ l a w (n+1)) (hn':n≤w)
  (hd:d≤890) (hm:e≤m)
  (ht:∀z∈I₀,∀i' j':ℕ,47205*j'+d*i'≤o.aQg w u (aab.width H) n→aaN u*j'≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i' (j'+1)):
  h=0:=by
 by_contra h₀
 obtain⟨k,hu,ho⟩:=node hp ((aab.ahg H).trans hh.index.le) (Plane.aPF hh.derivative) hn'
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_,_⟩,_⟩,_⟩:=hp
 obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope hpos
 have hk₀:0<k:=by exact_mod_cast ho.step
 refine(ad3.j9u had hbound hμ hk₀ hk).not_gt
  (j9W hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk₀ hk hτ hu ?_)
 intro z hz i' j' hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
 have h₃:κ*(μ*τ)<o.aQg w u (aab.width H) n+1:=hb.trans_lt (by linarith)
 have h₄:aaN u*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr hm)
 obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i' j' h₅ h₆
end aaa.aap
end
end PairReject
section PairBound
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable {G:ahI k} {η:I→ℕ} {V:Submodule k (ahJ k)}
variable {o:aiH}
theorem Trace.step [Module.Finite k V] (τ:Trace ρ fam D S)
  (h:Rich fam jets R H n) (g:Concrete k fam jets)
  (hn:¬ toE H∣toE G)
  (hm:H.totalDegree≤a) (hw:Raw.index H≤w)
  (hc:fET H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
  (ht:o.test H.totalDegree (Raw.index H) a w l e p i j=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,ajj (aSW ρ i) (word ρ fam i) G (η i))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=ajr (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b):
  ∃U:Submodule k (ahJ k),U≤V∧(finrank k V ≤
   (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
   ∀P∈U,Polynomial.C H∣P):=by
 have ht':=ht
 simp only[aiH.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
 obtain⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx,hy⟩,_⟩,_⟩:=ht'
 have h8:Raw.index H≤8:=by unfold igL at had;omega
 have hf:toE G∈flat.frame E G.totalDegree (Raw.index G):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hv:=j9X h.full g.toSetup hf hn hc h.aaS
 let I₀:=ajR (toE H) (toE G) jets (akt fam jets H)
 have hh:I₀.Nonempty:=by
  apply card_pos.mp
  exact_mod_cast (show(0:ℚ)<I₀.card from lt_trans (by positivity) hv)
 have hs:I₀⊆akt fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have hh':=h.full.restrict hs hh
 have hr:∀z∈I₀,eval (jets z) (pderiv 3 (toE H)) ≠0:=
  fun z hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 obtain⟨L,hL,hEL,ψ,hψ,hf⟩:=field h.full.prime
 have h₁:(toE H).totalDegree≤a:=(ajn _).le.trans hm
 have h₂:idx (toE H)≤w:=(ajo _).le.trans hw
 have h₃ (t:ℕ):=ahV hψ h.full.prime.ne_zero h₁ h₂ l t
 have h₄ (t:ℕ):=(ah7 hψ h.full.prime.ne_zero h₁ h₂ t).2
 simp_rw [ajn,ajo] at h₃ h₄
 have hq:=Plane.aPF h.full.derivative
 have hQ:=(ahg (toE H)).trans h.full.index.le
 have h₅:(∑t∈range (w+1),increment a w H.totalDegree (Raw.index H) (width (toE H)) t *
   o.aQg w (Raw.index H) (width (toE H)) t)≤o.cost a w H.totalDegree (Raw.index H) i j:=by
  have hr:=aiH.bg3 h₄ hA hR hq hQ hw hx
  have hy':=of_decide_eq_true (aaq.checked hy
   (show width (toE H)-3<Raw.index H-2 by omega))
  rw[Nat.sub_add_cancel hq] at hy'
  exact Nat.le_of_add_le_add_right (hr.trans hy')
 have h₆:=hV.trans ajl
 refine⟨_,inf_le_left,aab.aS6 (ajw hψ h.toAtom) h₆
  (ahX ψ l a w) (ahW ψ l a w) (fun _=>ahU) (fun t _=>h₃ t)
  (fun P hP=>ahQ ψ (ajv (h₆ hP))) h₅ ?_⟩
 intro t ht' y hy hy'
 refine aiH.aPM hh' g ht hv hr hψ hf ρ hy' ht' τ.wide le_rfl ?_
 exact fun z hz i' j' h1 h2=>τ.aS6 h8 hμ hη hψ ha hb hV hy hz h1 h2
end aaa.aap
end
end PairBound
section PairJoint
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable {G:ahI k} {η:I→ℕ} {V:Submodule k (ahJ k)}
variable {o o':aiH}
structure j9T (b u n c v p L h:ℕ):Prop where
 fEZ:∃(a w l m e δ i j x y:ℕ) (o o':aiH),
  fET b u c v n x∧fET c v b u p y ∧
  o.test b u a w l e x i j=true∧o'.test c v a w l e y i j=true ∧
  Biv.allowed (131071+h) L m e∧aji (b+c) (u+v) L h l a w m e δ
   (o.cost a w b u i j+o'.cost a w c v i j)
theorem Trace.joint (τ:Trace ρ fam D S)
  (h:Rich fam jets R H n) (g:Rich fam jets R G p) (hc:IsRelPrime (toE H) (toE G))
  (q:Concrete k fam jets)
  (hs:j9T H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) D.natDegree):
  False:=by
 obtain⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,ht,hu,ha,hM⟩:=hs.fEZ
 have h0:=h.prime.ne_zero
 have g0:=g.prime.ne_zero
 have hdg:=totalDegree_mul_of_isDomain h0 g0
 have hix:=aGc h0 g0
 let d:=131071+D.natDegree
 have he:=aFy h0 g0 d
 let L:=altitude d H+altitude d G
 let b:=ajr d L m e+D.natDegree*a
 have hb:=hM.ajs.size
 have hw:=hM.ajs.width
 have hc':IsRelPrime H G:=
  h.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h'=>
   (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ h'))
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 choose η hη using fun i=>aIG g.toAtom (aSW ρ i) (word ρ fam i)
 let V:=aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) (H*G) D (S.swap l) l a w d b
 have hV:V≤aGB k l a w d b:=ajl
 have hH:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w d b:=fun _ hP=>bmo h0 g0 hb hw hP
 have hG:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(η i+μ i)) G D
   (S.swap l) l a w d b:=by
  simp_rw [add_comm (η _) (μ _)]
  exact fun _ hP=>bmo g0 h0 (by omega) (by omega) (by rw[mul_comm G];exact hP)
 obtain⟨U,hU,hx'⟩:=τ.step h q (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
  (by omega:H.totalDegree≤a) (by omega:Raw.index H≤w) hx ht hμ hη ha rfl hH
 let _:Module.Finite k U:=Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k) hU
 obtain⟨W,hW,hy'⟩:=τ.step g q (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
  (by omega:G.totalDegree≤a) (by omega:Raw.index G≤w) hy hu hη hμ
  (by rw[add_comm (altitude _ G)];exact ha)
  (by rw[add_comm (altitude _ G)]) (hU.trans hG)
 have hz:=j9b hV hU hW hc' hx' hy'
 have hh (i:I):μ i+η i≤(H*G).totalDegree+Raw.index (H*G):=by
  have:=aHV h.toAtom (hμ i).divides
  have:=aHV g.toAtom (hη i).divides
  omega
 change aji _ _ L _ _ _ _ _ _ _ _ at hM
 unfold L at hM
 rw[←hdg,←hix,←he] at hM
 unfold V b L at hz
 rw[←he] at hz
 exact hz.not_gt (bmt hh (bmp h.toAtom g.toAtom τ.nonzero)
  τ.positive hM.aaS hM.small hM.aaR S.aAn (fun i=>(hμ i).times (hη i))
  IRSProfile.card_index hM.ajs hM.whole hM.extra)
end aaa.aap
end
end PairJoint
section PairPlan
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aab Biv adI aae abk.Geometry abk.agR
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y:ℕ}
open aaq
variable {h L δ:ℕ}
theorem j9V {z:Block} (ht:a≤l) (hx:z.as3 b u a w l 0 c i=true)
  (hh:h≤890) (hl:i≤L) (hr:L≤z.top)
  (hd:(131071+h)*b≤L):
  allowed (131071+h) L z.depth z.scale ∧
  aji b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.as3,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 have hV:=hm
 simp only[aTF,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 exact⟨a5n ha hr hh,aTG hm,hA,hR,ht,hw,
  amg.a5y ha hi hj (a5p hA hR h₀) (a5p hA hR h₁)
   (a5p hA hR h₂) (a5p hA hR h₃) hh hl hr hd⟩
theorem j9U (hf:aji b u L h l a w m e δ p) (hx:n≤p):
  aji b u L h l a w m e δ n:=by
 refine { hf with extra:=lt_of_le_of_lt ?_ hf.extra }
 unfold aDc
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _
structure igI where
 a:ℕ
 w:ℕ
 l:ℕ
 c:ℕ
 block:Block
 fst:aiH
 snd:aiH
def ready (b u:ℕ):ℕ→ List igI→Bool
 | i,[]=>decide ((b+u)*178276≤ i)
 | i,z::zs=>decide (z.a≤z.l) && z.block.as3 b u z.a z.w z.l 0 z.c i &&
   ready b u z.block.top zs
def ig4 (b u c v x y:ℕ) (z:igI):=
 let i:=z.w/3
 let j:=2*z.w/3
 z.fst.test b u z.a z.w z.l z.block.scale x i j &&
  z.snd.test c v z.a z.w z.l z.block.scale y i j &&
  decide (z.fst.cost z.a z.w b u i j+z.snd.cost z.a z.w c v i j≤z.c)
theorem aNJ {zs:List igI} (hr:ready (b+c) (u+v) i zs=true)
  (hf:zs.all (ig4 b u c v x y)=true) (hx:fET b u c v n x) (hy:fET c v b u p y)
  (hh:h≤890) (hl:i≤L) (ht:L<(b+c+(u+v))*178276) (hd:(131071+h)*(b+c)≤L):
  j9T b u n c v p L h:=by
 induction zs generalizing i with
 | nil=>rw[ready,decide_eq_true_eq] at hr;omega
 | cons z zs ih=>
  simp only[ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  rw[List.all_cons,Bool.and_eq_true] at hf
  by_cases he:L≤z.block.top
  · have⟨ha,hb⟩:=j9V hr.1.1 hr.1.2 hh hl he hd
    obtain⟨hz,_⟩:=hf
    simp only[ig4,Bool.and_eq_true,decide_eq_true_eq] at hz
    exact⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz.1.1,hz.1.2,ha,j9U hb hz.2⟩
  exact ih hr.2 hf.2 (by omega)
def a4x (b u n c v p:ℕ):=
 Below b u (251+b) (109+u) n∧Below c v (251+c) (109+v) p ∧
  ∀L h:ℕ,h≤890→(131071+h)*(b+c)≤L→ L<(b+c+(u+v))*178276 →
   j9T b u n c v p L h
theorem ihq {zs:List igI} (hr:ready (b+c) (u+v) (131071*(b+c)) zs=true)
  (hf:zs.all (ig4 b u c v x y)=true)
  (hc:fET b u c v n x∧fET c v b u p y ∧
   Below b u (251+b) (109+u) n∧Below c v (251+c) (109+v) p):
  a4x b u n c v p:=by
 refine⟨hc.2.2.1,hc.2.2.2,fun L h hh hd ht=>aNJ hr hf hc.1 hc.2.1 hh ?_ ht hd⟩
 exact(Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
end aaa.aap
end
end PairPlan
end
section
section MixedTotal
noncomputable section
namespace aaa.beu
variable{a b u w t:ℕ}
/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain(a w t:ℕ):=
 let z:=w+t/2-2*t
 let n:=min (t/2+1) (w+t/2+1-2*t)
 let h:=2*(a-(t-t/2))+2
 n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem j90(ha:w≤a)(t:ℕ):plain a w t=vol a w t:=by
 let z:=rem w t
 let n:=length w t
 let h:=2*(a-cut t)+2
 have hz:z≤h:=by unfold h z rem cut;omega
 let L:=6*(z+1)*(h-z)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ)= ↑(h-z):=by unfold h at *;omega
 have he:bew z (↑(h-z:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold bew L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 change n*(L-R)/12=(bew z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
 rw[hh,he,Nat.mul_sub]
 omega
def simple(a w b u q t:ℕ):=
 plain a w t-(if q≤t then plain (a-b) (w-u) (t-q) else 0)
theorem jYD(ha:w≤a)(ht:w-u≤a-b)(q:ℕ):
  simple a w b u q=count a w b u q:=by
 funext t
 simp only[simple,count,j90 ha,j90 ht]
end aaa.beu
namespace aaa.aap
variable{a b c d e i j l q r u w x z:ℕ}{xs:List Node}
open Finset
theorem h3u(i x:ℕ)(xs:List Node)(a w b u:ℕ):
  fRG (beu.simple a w b u 3) w 5 9 0 i x xs =
  fRG (beu.simple a w b u 3) (2*w/3) 5 9 0 i x xs:=by
 rw[fRH _ (by decide) (Nat.zero_le _),fRH _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+t/2+1-2*t=0:=by omega
 have hz:beu.plain a w t=0:=by
  simp only[beu.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 rw[beu.simple,hz,Nat.zero_sub,zero_mul]
end aaa.aap
end
end MixedTotal
section BevelBank
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aag
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
def nd3(b a w z p r:ℕ)(cuts:List ℕ):bl7 where
 eval:=fun t=>bhD a w z p r 0 t-bhD (a-b) (w-6) (z-2) (p-r) r (2*r) t
 abb:=if r=2 then 2 else 6
 valid:=fun i j=>if r=2 then
  bhM w z p 0 i j && bhM (w-6) (z-2) (p-r) (2*r) i j
  else bhG w z p 0 i j && bhG (w-6) (z-2) (p-r) (2*r) i j
 breaks:=cuts
def aak(b a w z p r:ℕ):= ∀t:ℕ,
  (fwc (a-b) (w-6) (z-2) (p-r) r (2*r) t).card≤(fwc a w z p r 0 t).card
theorem nd4(ha:bhB a w z p)(hr:r=2∨r=3)
  (ht:bhB (a-b) (w-6) (z-2) (p-r))(ho:aak b a w z p r):
  (nd3 b a w z p r cuts).Sound (aaQ a w z p r b 6 (2*r)):=by
 constructor
 · simp only[nd3]
   split<;>decide
 · intro t
   simp only[nd3,aaQ,Nat.cast_sub (ho t),mul_sub,bhD]
   simp only[
    aag.volume_eq ha.cap.aTs hr,aag.volume_eq ht.cap.aTs hr]
 · intro i j hh
   rcases hr with rfl|rfl
   · simp only[nd3,ite_true,Bool.and_eq_true] at hh ⊢
     exact(bhP ha hh.1).sub (bhP ht hh.2)
   simp only[nd3,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
   exact(bhJ ha hh.1).sub (bhJ ht hh.2)
theorem nd1(ha:bhB a w z p)(hr:r=2∨r=3)
  (ht:bhB (a-b) (w-6) (z-2) (p-r))
  (hs:(nd3 b a w z p r cuts).full w 0 i x xs=some c)
  (ho:aak b a w z p r):
  (∑t∈range (w+1),aaQ a w z p r b 6 (2*r) t*bdr 6 6 i x xs t)≤c:=by
 have he:=bl7.bmc (nd4 ha hr ht ho) (Nat.zero_le _) hs
 rw[←range_eq_Ico] at he
 simp only[bdr,show 6*radius 6=6 by decide,show ∀t:ℕ,6*t/6=t by intro t;omega]
 exact he
end aaa.aap
end
end BevelBank
section BevelCards
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
structure Basics(b u a w l e:ℕ):Prop where
 floor:aaI u≤a4T b u
 small:b*a<2130706433
 aaR:a≤l
 bound:l<18000000
 positive:0<e
 aaS:w≤a
 residual:w-u≤a-b
theorem aa2(h:aa1 b u a w l e i x xs=true):
  Basics b u a w l e∧aaz b u a w l e i x xs=true:=by
 rw[aa1,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure Card(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem card(h:aa1 b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→fRG (count a w b u q) w u q 0 i x xs≤c):
  Card b u a w l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>aat ha.positive hk ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[fRH _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[a5h ha.aaS ha.residual,total,adI.loop_eq]
 exact hv
structure jX5(b u a w z l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∃r:ℕ→ℕ,
  (∑t∈range (w+1),bgm.aaQ a w z b u u t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (r t)
theorem jYg(h:aa1 b u a w l e i x xs=true)(hu:0<u)
  (hf₁:biF a w z=true)(hf₂:biF (a-b) (w-u) (z-2)=true)
  (hs:fRG (fw5 a w z b u u) w u u 0 i x xs≤c):
  jX5 b u a w z l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 refine⟨ha,bdr u u i x xs,?_,fun t ht=>aat ha.positive le_rfl ht hc⟩
 rw[fRH _ hu (Nat.zero_le _),←range_eq_Ico] at hs
 rw[fxj (biG hf₁) (biG hf₂),fxi,adI.loop_eq]
 exact hs
structure aad(b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 abd:aak b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),aag.aaQ a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)
def nd5(c:ℕ)(o:Option ℕ):Bool:=
 match o with
 | none=>false
 | some z=>decide (z≤c)
theorem nd6{o:Option ℕ}(h:nd5 c o=true):
  ∃z,o=some z∧z≤c:=by
 cases o with
 | none=>contradiction
 | some z=>exact⟨z,rfl,of_decide_eq_true h⟩
theorem nd2(h:aa1 b 6 a w l e i x xs=true)
  (hf₁:fRD a w z p=true)(hf₂:fRD (a-b) (w-6) (z-2) (p-r)=true)
  (hr:r=2∨r=3)(hs:nd5 c ((nd3 b a w z p r cuts).full w 0 i x xs)=true):
  aad b 6 a w z p r l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 obtain⟨c₀,hc₀,ad3⟩:=nd6 hs
 exact⟨ha,hr,fun ho=>⟨bdr 6 6 i x xs,(nd1 (fRE hf₁) hr (fRE hf₂) hc₀ ho).trans ad3,
  fun t ht=>aat ha.positive le_rfl ht hc⟩⟩
def bmx(b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(aai b u a w l e k y∨aaj b u a w l e k y)
structure nd0(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∃r:ℕ→ℕ,
  (∑t∈range (w+1),bev a w b u 3 t*r t)≤c ∧
   ∀t≤w,bmx b u a w l e t (r t)
theorem cardM(h:aa1 b 6 a w l e i x xs=true)
  (hs:fRG (beu.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c):
  nd0 b 6 a w l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 refine⟨ha,bdr 5 9 i x xs,?_,?_⟩
 · rw[←h3u,beu.jYD ha.aaS ha.residual,
    fRH _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [beu.count_eq ha.aaS ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=aaV ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end aaa.aap
end
end BevelCards
end
section
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem aft{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*radius u₁*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  rw[h₆]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*radius u₁*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.aff hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈aab.afq φ l a w (w+1):=by
  refine(aab.afg le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine aab.afC.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=aag.afB.mp (aag.afD.mp hF x hx)
  refine aab.afA.mpr ⟨h1,h2,?_⟩
  rw[aab.aen]
  rw[adI.ad8] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem afu{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*radius u₁*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  rw[h₆]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*radius u₁*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.aff hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈aab.afq φ l a w (w+1):=by
  refine(aab.afg le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine aab.afC.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=aag.afB.mp (aag.afD.mp hF x hx)
  refine aab.afA.mpr ⟨h1,h2,?_⟩
  rw[aab.aen]
  rw[adI.ad8] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem afp{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (page:aad b u₁ a w z₀ p₀ r₂ l e c)
  (hs:Mixed b u₁ a w l e u₁ n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (aft hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (afu hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap
end
end
end
section
noncomputable section
namespace aaa.aap
set_option backward.isDefEq.respectTransparency false
open Biv aab adI
variable{a b c e h i j l m p q u w L:ℕ}
/-- The lower endpoint varies linearly on this height interval. -/
private theorem dZp(hf:891≤h)(hh:h≤1096)(hline:aTy p q 891 h 1096)
  (hi:i=(131071+891)*b∨132167*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i (132167*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+891≤132167))]
   exact((aTy.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132167 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact aTy.fixed ..
def Block.dZq(b u a w l c i:ℕ)(z:Block):Bool:=
 let m:=z.depth
 let e:=z.scale
 let j:=z.top
 let δ:=z.charge
 decide ((i=(131071+891)*b∨132167*b≤ i)∧132167*b≤j ∧
  e*(j+178276-131071-891)+j+131071*(a-b)≤m*178276) &&
  corner b u a w l m e δ c i 891 &&
  corner b u a w l m e δ c (max i (132167*b)) 1096 &&
  corner b u a w l m e δ c j 891 &&
  corner b u a w l m e δ c j 1096 &&
  aTF b u a w m e δ
/-- Interpolate both endpoint heights, then interpolate between the two pole degrees. -/
theorem dZo{z:Block}(ht:a≤l)(hx:z.dZq b u a w l c i=true)
  (hf:891≤h)(hh:h≤1096)(hl:i≤L)(hr:L≤z.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L z.depth z.scale ∧
  aji b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.dZq,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha {x y:ℕ} (hlo:891≤y) (hhi:y≤1096) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178276-(131071+y)≤j+178276-131071-891 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071-891 by omega)
  unfold ajr
  omega
 have hV:=hm
 simp only[aTF,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 refine⟨ha hf hh hr,aTG hm,hA,hR,ht,hw,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:891≤1096:=by decide
 have h₄:=amg.linear hp (dZp hf hh hq hi) hq
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (a5p hA hR h₀) (a5p hA hR h₁)
 have h₅:=amg.linear hp (aTy.fixed p q j) hq
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (a5p hA hR h₂) (a5p hA hR h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact amg.linear hrs hline (aTy.fixed r s h) hlow (ha hf hh hr) htop h₄ h₅
end aaa.aap
end
end
