import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.LinearSmallFast19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 44000000
set_option maxRecDepth 18000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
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
open aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open aaq
structure aTe(f:Family) (y:K→ Coord→E) (R H:MvPolynomial Coord (Polynomial k))
  : Prop extends Rich f y R H (primary.agx (index H)) where
 cap:possible aSA H.totalDegree (index H)
 choice:aPh f y R H
end aaa.Raw
end
end
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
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
structure Source(ρ:K →+* k) (fam:Family) (R:ahI k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 seed:Seed fam (ajD E ρ fam) R
 fits:accepts (aSW ρ) (word ρ fam) 186 R
 table:Nonempty (Concrete k fam (ajD E ρ fam))
end aaa.adI
end
end
section
/-! Combining the regular and exceptional points in a single proper section. -/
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
theorem aTn(h:Rich fam jets R H n)(g:Setup fam jets)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.aaR,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 have hf:toE F∈flat.frame E a w:=by
  rw[aCi,ajn,ajo]
  exact aF7.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hd:=flat.azZ.mp hH
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.azZ.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
 refine lt_of_lt_of_le (Nat.cast_lt.mpr h.aaS) (h.full.intersection g
  (flat.azS hf hp) ?_ ?_)
 · intro he
   rcases h.full.prime.dvd_or_dvd he with h₁|h₂
   · exact hn ((aEQ h.prime h.degree_pos).mp h₁)
   exact afh h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 intro z hz'
 obtain⟨hl,he⟩:=mem_filter.mp hz'
 rw[map_mul,mul_eq_zero,pderiv_map]
 exact or_iff_not_imp_right.mpr fun ht=>
  aK2.mpr (hz z hl (aK2.mp he) (mt aK2.mpr ht))
end aaa.adI
end
end
section
/-! Removing a tall fixed factor never exhausts the available contact at the grid. -/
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
variable{ι:Type}{pin msg:ι→k}
variable[CharP k 2130706433]
theorem aTo(hH:Atom R H)(hh:(H.totalDegree+Raw.index H)*178276≤altitude d H)
  (hf:F≠0)(ha:altitude d F< m*178276)(hp:accepts pin msg m F)
  (hb:F∈box k a w w):
  ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178276∧accepts pin msg n G:=by
 suffices ∀q,∀F∈box k a w w,F.totalDegree<q→F≠0 →
   ∀m,altitude d F< m*178276→accepts pin msg m F →
   ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178276∧accepts pin msg n G from
  this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
 intro q
 induction q with
 | zero=>exact fun _ _ h=>False.elim (Nat.not_lt_zero _ h)
 | succ q ih=>
  intro F hb hq hf m ha hp
  by_cases he:H∣F
  · obtain⟨G,rfl⟩:=he
    have hn:=right_ne_zero_of_mul hf
    have hr:=hH.prime.ne_zero
    rw[aF7,totalDegree_mul_of_isDomain hr hn,aGc hr hn] at hb
    rw[totalDegree_mul_of_isDomain hr hn] at hq
    rw[aFy hr hn] at ha
    have hd:=hH.degree_pos
    refine ih G (aF7.mpr ⟨by omega,by omega⟩) (by omega) hn
     (m-(H.totalDegree+Raw.index H)) ?_ ?_
    · rw[Nat.sub_mul]
      omega
    intro i
    obtain⟨j,hj⟩:=aIG hH (pin i) (msg i)
    exact(pow_dvd_pow _ (Nat.sub_le_sub_left (aHV hH hj.divides) _)).trans
     (hj.cancel.mp (hp i))
  exact⟨F,hb,he,m,ha,hp⟩
end aaa.adI
end
end
section
/-! A sufficiently cheap grid quotient excludes a heavy fixed factor, including the separate high-height case. -/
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
def ajh(fam:Family)(d:ℕ):=
 ∀z∈fam.aaR,(fam.g z).natDegree≤d
theorem aTj(ρ:K →+* k)(fam:Family)(hz:z∈fam.aaR):
  ∃s:Finset I,s.card=178276 ∧
   ∀i∈s,((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i:=by
 obtain⟨s,hs,hc⟩:=fam.aTi hz
 refine⟨s,hc,fun i hi=> ?_⟩
 rw[aSW,Polynomial.eval_map_apply,fam.am3.mp (hs hi)]
 rfl
theorem aTt(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178276≤altitude d H)
  (hd:d≤131961)(ht:ajh fam d):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (251+H.totalDegree) (109+Raw.index H):=by
 obtain⟨G,hb,hn,t,hg,ha⟩:=aTo h.toAtom hh g.seed.ne
  ((aFx hd R).trans_lt g.seed.height) g.fits
  (aF7.mpr ⟨g.seed.degree,g.seed.order⟩)
 obtain⟨table⟩:=g.table
 apply aTn h table.toSetup hb hn
 intro z hz h₁ _
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 apply aKY (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
  hs (μ:=fun _=>t) (H:=H) _ h₁
 · rw[sum_const,smul_eq_mul,hc,mul_comm]
   exact hg
 exact fun i=>⟨0,by rw[mul_zero,sub_zero];exact ha i⟩
theorem aTk(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:ajh fam d)(hm:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hg:aKm d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 apply aTn h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
end aaa.adI
end
end
section
/-! Separate the ordinary and small-degree exclusions into pure numerical statements. -/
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
open aaa.adH aaa.adH.Flat
theorem aTq(h:Rich fam jets R H n)(g:Nonempty (Concrete k fam jets))
  (hd:ajh fam d)(hm:ajs H.totalDegree (Raw.index H) a w j (aTw H) m e δ=true)
  (hg:aTh H.totalDegree (Raw.index H) a w j (aTw H) d
    (ajr d (altitude d H) m e) (altitude d H) δ):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 have ha:=h.toAtom
 have ht:∀i,aaa.adI.ajj (aSW ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 obtain⟨F,hF,hn,he⟩:=aaa.adH.Flat.separate ha ht IRSProfile.card_index hm hg
 change F∈awu k a w w d (ajr d (altitude d H) m e) at hF
 obtain⟨table⟩:=g
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 apply aTn h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
def Tight(d b u n a w m:ℕ):=
 d≤132080∧a+b≤7652 ∧
 m*178276+(132080-d)*a+33189205+(a+b+(w+u))*102332<2130706433 ∧
 7732000000*mv b u (ajL b u) (a+b) (w+u)<720*n
instance:Decidable (Tight d b u n a w m):=by unfold Tight;infer_instance
theorem aTv(h:Rich fam jets R H n)
  (g:Concrete k fam jets)(hr:Seed fam jets R)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.aaR,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0)
  (hh:altitude d F< m*178276)
  (hc:Tight d H.totalDegree (Raw.index H) n a w m):False:=by
 obtain⟨hd,hdeg,hg,hnn⟩:=hc
 have hf:toE F∈flat.frame E a w:=by
  rw[aCi,ajn,ajo]
  exact aF7.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.azZ.mpr ⟨((flat.azZ.mp hH).1.pd 3).mono (Nat.sub_le ..),
   ((flat.azZ.mp hH).2.pd 3).mono (Nat.sub_le ..)⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hcap:toE G∈flat.frame E (a+H.totalDegree) (w+Raw.index H):=by
  rw[hmap];exact flat.azS hf hp
 have hout:toE G∉Ideal.span {toE H}:=by
  rw[hmap]
  intro he
  rcases h.full.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp he) with h₁|h₂
  · exact hn ((aEQ h.prime h.degree_pos).mp h₁)
  exact afh h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 have heval:∀z∈akt fam jets H,eval (jets z) (toE G)=0:=by
  intro z hz'
  obtain⟨hl,he⟩:=mem_filter.mp hz'
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht=>
   aK2.mpr (hz z hl (aK2.mp he) (mt aK2.mpr ht))
 have hs:aeU k (toE G):=by
  refine⟨G,_,_,⟨?_,?_⟩,hg,rfl⟩
  · have hG:G≠0:=by
     intro he
     exact hout (by rw[he,map_zero];exact zero_mem _)
    have hh':altitude 132080 F≤ m*178276+(132080-d)*a:=by
     apply aFw.mpr
     intro i hi
     have h₀:i.degree≤a:=(le_totalDegree hi).trans (aF7.mp hb).1
     have h₁:=(af6 d F i hi).trans hh.le
     have h₂:=Nat.mul_le_mul_left (132080-d) h₀
     rw[show 132080=d+(132080-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
     exact Nat.add_le_add h₁ h₂
    have hh'':avX Fin.val (H.totalDegree+Raw.index H) 33189205 H:=by
     constructor
     · intro i hi
       have h₀:=(le_totalDegree hi).trans (h.toAtom.degree hr)
       have h₁:=(af6 131961 H i hi).trans (h.toAtom.aHa hr).le
       omega
     · intro i hi
       exact Nat.add_le_add (le_totalDegree hi) (le_weightedTotalDegree Fin.val hi)
    apply aFw.mp
    rw[show G=F*pderiv 3 H from rfl,aFy (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
    exact Nat.add_le_add hh' (aFw.mpr (aeP.aFe hh'').1)
  intro i hi
  have H₀:=hcap
  rw[aCi,ajn,ajo] at H₀
  exact Nat.add_le_add ((le_totalDegree hi).trans H₀.1)
   ((le_weightedTotalDegree Fin.val hi).trans H₀.2)
 obtain⟨B,l,hB⟩:=aE2 h.full.low h.full.small
 have hband:=hB.band h.full.toTypeCap h.full.active
 have hj:=g.afc h.full.inside
 have hrate:=hband.solid g.afn g.properties hj (h.toAtom.box hr) (by decide)
  ⟨_,hout,(aCi.mp hcap).1.trans hdeg,hs,heval⟩
 have aCF:=hband.aCF g.afn (by decide) hj (w₀:=fun _=>1)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact h.full.afN z hz))
  (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hrate
 rw[←aCa hB.toStandard] at hcap
 have hh₁:=(h.full.model hB.toRoom).aCA aCF hout hcap
 rw[filter_true_of_mem heval] at hh₁
 have he:(7732000000:ℚ)*(mv H.totalDegree (Raw.index H) (ajL H.totalDegree (Raw.index H))
   (a+H.totalDegree) (w+Raw.index H):ℚ)<720*n:=by exact_mod_cast hnn
 rw[ajK (show 33*ajQ (Raw.index H)≤ajL H.totalDegree (Raw.index H) from le_max_left ..),←hB.aDD] at he
 have heq:=aDN hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7732000000
 have hn₁:=Nat.cast_lt (α:=ℚ) |>.mpr h.aaS
 linarith only[hh₁,he,heq,hn₁]
theorem aTu(h:Rich fam jets R H n)(hr:Seed fam jets R)
  (g:Nonempty (Concrete k fam jets))
  (hd:ajh fam d)(hm:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hg:aKm d (altitude d H) H.totalDegree (Raw.index H) a w m e δ)
  (hc:Tight d H.totalDegree (Raw.index H) n a w m):False:=by
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 apply aTv h table hr hb hn _ (hh.trans_le (Nat.sub_le ..)) hc
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
def aTg(d b u n r L:ℕ):=
 ∃a w y m e δ,ajs b u a w y r m e δ=true ∧
  aTh b u a w y r d (ajr d L m e) L δ∧Below b u (a+b) (w+u) n
structure aTf(d b u n:ℕ):Prop where
 aTs:Below b u (251+b) (109+u) n
 abd:∀L:ℕ,d*b≤L→ L≤(b+u)*178276 →
  ∀r:ℕ,b≤r→ r≤b+u →
   (∃a w m e δ,aKn b u a w m e δ∧aKm d L b u a w m e δ∧Below b u (a+b) (w+u) n) ∨
   aTg d b u n r L ∨
   (∃a w m e δ,aKn b u a w m e δ∧aKm d L b u a w m e δ∧Tight d b u n a w m)
theorem aTm(g:Source ρ fam R E)(h:Rich fam jets R H n)
  (hh:aTf d H.totalDegree (Raw.index H) n)
  (hd:d≤131961)(hf:ajh fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178276≤altitude d H
 · exact hh.aTs.sound.not_ge (aTt h g he hd hf).le
 have hs:=aaa.adH.aTr H
 rcases hh.abd (altitude d H) (aFu d h.prime.ne_zero) (le_of_not_ge he)
  (aaa.adH.aTw H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
 · exact hc.sound.not_ge (aTk h g hf hm hg).le
 · exact hc.sound.not_ge (aaa.adI.aTq h g.table hf hm hg).le
 exact aTu h g.seed g.table hf hm hg hc
end aaa.adI
end
end
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixSpan
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure m0Y where
 D:ℕ
 W:ℕ
 H:ℕ
 P:ℕ
 K:ℕ
 R:ℕ
 N:ℕ
 M:ℕ
namespace m0Y
abbrev m2l:=ℕ×ℕ
def m2j(T:m0Y):List m2l:=
 if T.W=95 then [(43,47),(41,49),(39,51),(37,56)] else [(40,43),(38,45),(36,47),(34,50)]
def bhC(T:m0Y)(i c d:ℕ):=
 T.m2j.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem m2d{T:m0Y}{q:m2l}:
  q∈T.bhC i c d↔q∈T.m2j∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[bhC,List.mem_filter,decide_eq_true_eq]
def m2n(v:m2l→ℕ):List m2l→m2l
 | []=>(0,0)
 | z :: zs=>
  let y:=m2n v zs
  if zs=[]∨v z≤v y then z else y
theorem m4L(v:m2l→ℕ)(zs:List m2l)(hn:zs≠[]):
  m2n v zs∈zs:=by
 induction zs with
 | nil=>exact(hn rfl).elim
 | cons z zs ih=>
  rw[m2n]
  split
  · exact List.mem_cons_self
  · rename_i h
    exact List.mem_cons_of_mem _ (ih (fun he=>h (Or.inl he)))
def count(T:m0Y)(i b c d:ℕ):=
 min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))
def aBV(T:m0Y)(i b c d:ℕ)(q:m2l):Line:=
 aQ9 (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def m2w(T:m0Y)(i b c d:ℕ)(q:m2l):=
 (T.aBV i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:m0Y)(i b c d:ℕ):=
 m2n (T.m2w i b c d) (T.bhC i c d)
def Ok(T:m0Y)(i a b c d:ℕ):=
 i≤T.N∧i+a+b+c+d≤T.D∧4*i+b+2*c+3*d≤T.W∧i+d≤T.H ∧
 i+c+d≤T.P∧2*i+c+2*d≤T.R∧2*i+a+b+c+d+(b+c+d)≤T.K∧T.bhC i c d≠[]
def agx(T:m0Y)(i a b c d:ℕ):=
 let q:=T.pick i b c d
 due i T.M (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) (T.K-2*i) a b c d
theorem m4M{S:Submodule k (Stream k)}{T:m0Y}{q:m2l}
  (ok:T.Ok i a b c d)(hq:q∈T.bhC i c d)
  (ih:∀j,j< i→ ∀{a b c d h},T.Ok j a b c d→atom α j h a b c d∈S)
  {x:Stream k}(ht:Pack α (i+a+b+c+d) (i+(T.K-2*i)-(a+b+c+d)) (4*i+(T.W-4*i))
    (i+(min T.H (q.2/2)-i)) (i+(min T.P q.1-i)) (2*i+(min T.R q.2-2*i)) i x):x∈S:=by
 obtain⟨h₁,h₂,h₃⟩:=m2d.mp hq
 induction ht with
 | zero=>exact S.zero_mem
 | add _ _ h₁ h₂=>exact S.add_mem h₁ h₂
 | sub _ _ h₁ h₂=>exact S.sub_mem h₁ h₂
 | base j h a' b' c' d' _ _ _ _ _ _ hj=>
  apply ih j hj
  unfold Ok at *
  refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact List.ne_nil_of_mem (m2d.mpr ⟨h₁,by omega,by omega⟩)
variable{S:Submodule k (Stream k)}{T:m0Y}
theorem reduce(kill:∀x:Stream k,(∀y,aGg α^T.M∣x y)→x∈S)
  (aKV:∀i h a b c d,T.Ok i a b c d→h<T.agx i a b c d→atom α i h a b c d∈S)
  (ok:T.Ok i a b c d):atom α i h a b c d∈S:=by
 induction i using Nat.strong_induction_on generalizing h a b c d with
 | ind i ih=>
  suffices ∀u v h a b c d,T.Ok i a b c d→T.W-(b+2*c+3*d)<u→T.R-(c+2*d)<v →
    atom α i h a b c d∈S from this (T.W+1) (T.R+1) _ _ _ _ _ ok (by omega) (by omega)
  clear ok h a b c d
  intro u
  induction u with
  | zero=>intros;omega
  | succ u hu=>
   intro v
   induction v with
   | zero=>intros;omega
   | succ v hv=>
    intro h a b c d ht he hf
    by_cases hh:h<T.agx i a b c d
    · exact aKV _ _ _ _ _ _ ht hh
    have h₀:T.Ok i a b c d:=ht
    let pt:=T.pick i b c d
    have sel:pt∈T.bhC i c d:=m4L _ _ ht.2.2.2.2.2.2.2
    obtain⟨hs₁,hs₂,hs₃⟩:=m2d.mp sel
    unfold Ok at ht
    change ¬h<due i T.M (T.W-4*i) (min T.H (pt.2/2)-i)
     (min T.P pt.1-i) (min T.R pt.2-2*i) (T.K-2*i) a b c d at hh
    refine exchange (by omega) (by omega) (by omega) (by omega) (by omega) (le_of_not_gt hh)
     kill (fun _ hx=>m4M h₀ sel ih hx) ?_
    intro h' a' b' c' d' hd hw hw' hr h₁ h₂ h₃ h₄
    have ht':T.Ok i a' b' c' d':=by
     unfold Ok
     refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
     exact List.ne_nil_of_mem (m2d.mpr ⟨hs₁,by omega,by omega⟩)
    by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
    · exact hv _ _ _ _ _ ht' (by omega) (by omega)
    exact hu (T.R+1) _ _ _ _ _ ht' (by omega) (by omega)
end m0Y
end aaa.adI.Mix
end
end PartP16MixSpan
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace m0Y
variable{T:m0Y}{x:Shape}
instance (T:m0Y) (i a b c d:ℕ):Decidable (T.Ok i a b c d):=by
 unfold Ok
 infer_instance
def tiles(T:m0Y)(i:ℕ):=(entries (T.D-i) (T.W-4*i) (T.H-i)).filter
 (fun x=>T.Ok i (x 0) (x 1) (x 2) (x 3))
theorem afH:x∈T.tiles i↔T.Ok i (x 0) (x 1) (x 2) (x 3):=by
 rw[tiles,mem_filter,entry,adW,ad8]
 unfold Ok
 by_cases hx:T.bhC i (x 2) (x 3)=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
def charge(T:m0Y)(i:ℕ)(x:Shape):=T.agx i (x 0) (x 1) (x 2) (x 3)
def aav(T:m0Y)(i:ℕ):= ∑x∈T.tiles i,T.charge i x
def af6(T:m0Y)(i:ℕ):=T.M*178295-i*132145
def size(T:m0Y)(i:ℕ):= ∑x∈T.tiles i,(T.af6 i-132145*x.degree)
def clipped(T:m0Y)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if T.Ok i 0 b c d then f b c d else 0
theorem form(T:m0Y)(i:ℕ)(F:Shape→ℕ)(f:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,T.Ok i 0 b c d →
   f b c d= ∑a∈range (T.count i b c d),F (vec a b c d)):
  rows (T.W-4*i) (T.H-i) (T.clipped i f)= ∑x∈T.tiles i,F x:=by
 rw[tiles,sum_filter]
 refine aG2 fun b c d _ _=> ?_
 have eq (a:ℕ):T.Ok i (vec a b c d 0) (vec a b c d 1) (vec a b c d 2) (vec a b c d 3)↔
   T.Ok i 0 b c d∧a<T.count i b c d:=by
  change T.Ok i a b c d↔_
  unfold Ok count
  by_cases hx:T.bhC i c d=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
 by_cases h:T.Ok i 0 b c d
 · rw[clipped,if_pos h,hs _ _ _ h]
   have hn:T.count i b c d≤(T.D-i)+1-(b+c+d):=by unfold count;omega
   refine Eq.trans ?_ (sum_subset (range_mono hn) ?_)
   · refine sum_congr rfl fun a ha=> ?_
     rw[if_pos ((eq a).mpr ⟨h,mem_range.mp ha⟩)]
   intro a ha he
   rw[if_neg (fun hx=>he (mem_range.mpr ((eq a).mp hx).2))]
 rw[clipped,if_neg h]
 exact(sum_eq_zero fun a _=>if_neg (fun hx=>h ((eq a).mp hx).1)).symm
def area(T:m0Y)(i b c d:ℕ):=
 aOe (T.af6 i-(b+c+d)*132145) 132145 (T.count i b c d)
def cost(T:m0Y)(i b c d:ℕ):=
 T.m2w i b c d (T.pick i b c d)
theorem blU(T:m0Y)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i))=T.size i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 rw[area,aQb (by decide)]
 refine sum_congr rfl fun a _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change T.af6 i-((b+c+d)*132145+a*132145)=T.af6 i-132145*(a+b+c+d)
 rw[show(b+c+d)*132145+a*132145=132145*(a+b+c+d) by ring]
theorem a5q(T:m0Y)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.cost i))=T.aav i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 change (T.aBV i b c d (T.pick i b c d)).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i=_
 exact Line.sum_eq _ _ _ (by unfold count;omega)
def m2y(T:m0Y)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤T.H-i then
  loop (fun c=>loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1))
   ((T.W-4*i-3*d)/2+1) else 0
end m0Y
end aaa.adI.Mix
end
end PartP16MixRows
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixModel
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace m0Y
variable{T:m0Y}{x:Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
abbrev Output(α:k) (m:ℕ):=ahI k→Image α m
def record(α:k)(m:ℕ):Stream k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.proj y)
def bhv(α:k)(m i:ℕ):ahI k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.mulLeft k (bm1 α y^i))
def keys(T:m0Y):=(range (T.N+1)).sigma fun i=>
 (T.tiles i).sigma fun x=>range (T.charge i x)
theorem bfU(T:m0Y):T.keys.card= ∑i∈range (T.N+1),T.aav i:=by
 simp[keys,card_sigma,aav]
def col(α:k)(T:m0Y)(j: ↥T.keys):=
 let x:=j.val.2.1
 record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))
def ayn(α:k)(T:m0Y):Submodule k (Output α T.M):=
 Submodule.span k (Set.range (col α T))
instance m3W:Module.Finite k (ayn α T):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bound(α:k)(T:m0Y):
  finrank k (ayn α T)≤ ∑i∈range (T.N+1),T.aav i:=by
 rw[ayn,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bf6(α:k)(h:ℕ)(ht:T.Ok i a b c d):
  bhv α T.M i ((aHr α).raw h a b c d)∈ayn α T:=by
 let S:=(ayn α T).comap (record α T.M)
 have kill (x:Stream k) (hx:∀y,aGg α^T.M∣x y):x∈S:=by
  change record α T.M x∈ayn α T
  have hz:record α T.M x=0:=by
   ext1 y
   exact aGV.mpr (hx y)
  rw[hz]
  exact Submodule.zero_mem _
 have aKV (j h a b c d:ℕ) (ok:T.Ok j a b c d) (hh:h<T.agx j a b c d):
   atom α j h a b c d∈S:=by
  have hm:(⟨j,⟨vec a b c d,h⟩⟩:Σ _:ℕ,Σ _:Shape,ℕ)∈T.keys:=
   mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
    mem_sigma.mpr ⟨afH.mpr ok,mem_range.mpr hh⟩⟩
  change record α T.M (atom α j h a b c d)∈Submodule.span k (Set.range (col α T))
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
 exact reduce (h:=h) kill aKV ht
theorem bf7(α:k)(h:ℕ)(ht:T.Ok i a b c d)(P:Polynomial k):
  bhv α T.M i (cc P*(aHr α).raw h a b c d)∈ayn α T:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(ht:T.Ok i a b c d)(P:Polynomial k):
  bhv α T.M i (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   ayn α T:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok i j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=bf7 α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[aHr,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem bfW(α β:k)(hx:x∈T.tiles i)(P:Polynomial k):
  bhv α T.M i (aHn α β (monomial x P))∈ayn α T:=by
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β (afH.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change bhv α T.M i (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def d3f(k:Type)[Field k](T:m0Y)(i:ℕ):=
 aG5 k (T.tiles i) (fun x=>T.af6 i-132145*x.degree)
instance m3X:Module.Finite k (d3f k T i):=aHg
theorem bfH:
  d3f k T i≤awu k (T.D-i) (T.W-4*i) (T.H-i) 132145 (T.af6 i):=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(hF:F∈d3f k T i):
  bhv α T.M i (aHn α β F)∈ayn α T:=by
 rw[F.as_sum,map_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β (aG7.mp hF x hx).1 _
end m0Y
end aaa.adI.Mix
end
end PartP16MixModel
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def base:m0Y:=⟨213,95,28,43,268,56,0,158⟩
def side(m:ℕ):m0Y:=⟨212,90,25,40,266,50,0,m⟩
def axa(k:Type)[Field k](T:m0Y)(D YB:ℕ):=
 aG5 k (T.tiles 0) (fun x=>YB-D*x.degree)
def m2i(T:m0Y)(D YB:ℕ):=
 ∑x∈T.tiles 0,(YB-D*x.degree)
def gcP(T:m0Y)(D YB b c d:ℕ):=
 aOe (YB-(b+c+d)*D) D (T.count 0 b c d)
variable{T:m0Y}{D YB:ℕ}
instance kdh:Module.Finite k (axa k T D YB):=aHg
theorem m2e(k:Type)[Field k](T:m0Y)(D YB:ℕ):
  finrank k (axa k T D YB)=m2i T D YB:=
 aG6 ..
theorem m2f:
  axa k T D YB≤awu k T.D T.W T.H D YB:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem hGB(T:m0Y)(D YB:ℕ)(hD:0<D):
  rows T.W T.H (T.clipped 0 (gcP T D YB))=m2i T D YB:=by
 refine T.form 0 _ _ ?_
 intro b c d hw
 rw[gcP,aQb hD]
 refine sum_congr rfl fun a _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change YB-((b+c+d)*D+a*D)=YB-D*(a+b+c+d)
 rw[show(b+c+d)*D+a*D=D*(a+b+c+d) by ring]
theorem m2h(α:k)(T:m0Y)(h:T.N=0):
  finrank k (m0Y.ayn α T)≤T.aav 0:=by
 simpa only[h,Nat.zero_add,Finset.sum_range_one] using m0Y.bound α T
theorem m2k:
  base.Ok 0 a b c d↔a+b+c+d≤213∧b+2*c+3*d≤95 ∧
   a+2*(b+c+d)≤268∧base.bhC 0 c d≠[]:=by
 have hp (h:base.bhC 0 c d≠[]):d≤28∧c+d≤43∧c+2*d≤56:=by
  obtain⟨x,hx⟩:=List.exists_mem_of_ne_nil _ h
  obtain⟨hs,h₁,h₂⟩:=m2d.mp hx
  simp only[base,m2j,if_true,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl<;>dsimp only at *<;>omega
 constructor
 · intro h
   change 0≤0∧0+a+b+c+d≤213∧4*0+b+2*c+3*d≤95∧0+d≤28 ∧
    0+c+d≤43∧2*0+c+2*d≤56∧2*0+a+b+c+d+(b+c+d)≤268∧_ at h
   exact⟨by omega,by omega,by omega,h.2.2.2.2.2.2.2⟩
 · rintro ⟨h₁,h₂,h₃,h₄⟩
   have:=hp h₄
   change 0≤0∧0+a+b+c+d≤213∧4*0+b+2*c+3*d≤95∧0+d≤28 ∧
    0+c+d≤43∧2*0+c+2*d≤56∧2*0+a+b+c+d+(b+c+d)≤268∧_
   exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,h₄⟩
theorem m03(m:ℕ):
  (side m).Ok 0 a b c d↔a+b+c+d≤212∧b+2*c+3*d≤90 ∧
   a+2*(b+c+d)≤266∧(side 158).bhC 0 c d≠[]:=by
 have hp (h:(side 158).bhC 0 c d≠[]):d≤25∧c+d≤40∧c+2*d≤50:=by
  obtain⟨x,hx⟩:=List.exists_mem_of_ne_nil _ h
  obtain⟨hs,h₁,h₂⟩:=m2d.mp hx
  simp only[side,m2j,show ¬(90:ℕ)=95 by decide,if_false,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl<;>dsimp only at *<;>omega
 constructor
 · intro h
   change 0≤0∧0+a+b+c+d≤212∧4*0+b+2*c+3*d≤90∧0+d≤25 ∧
    0+c+d≤40∧2*0+c+2*d≤50∧2*0+a+b+c+d+(b+c+d)≤266∧_ at h
   exact⟨by omega,by omega,by omega,h.2.2.2.2.2.2.2⟩
 · rintro ⟨h₁,h₂,h₃,h₄⟩
   have:=hp h₄
   change 0≤0∧0+a+b+c+d≤212∧4*0+b+2*c+3*d≤90∧0+d≤25 ∧
    0+c+d≤40∧2*0+c+2*d≤50∧2*0+a+b+c+d+(b+c+d)≤266∧_
   exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,h₄⟩
variable{M:Type} [AddCommGroup M][Module k M]
variable{V:Submodule k M}{R:ahI k →ₗ[k] M}
theorem m2g(hn:T.N=0)
  (kill:∀x,aGg α^T.M∣x→R x=0)
  (aKV:∀h a b c d,T.Ok 0 a b c d→h<T.agx 0 a b c d →
    R ((aHr α).raw h a b c d)∈V)
  (ht:T.Ok 0 a b c d):
  R ((aHr α).raw h a b c d)∈V:=by
 let W:=V.comap (R.comp (LinearMap.proj (0:ahI k):Mix.Stream k →ₗ[k] ahI k))
 have hk (x:Mix.Stream k) (hx:∀y,aGg α^T.M∣x y):x∈W:=by
  change R (x 0)∈V
  rw[kill _ (hx _)]
  exact Submodule.zero_mem _
 have hp (j h a b c d:ℕ) (hy:T.Ok j a b c d) (hh:h<T.agx j a b c d):
   atom α j h a b c d∈W:=by
  have h₀:j=0:=by have:=hy.1;omega
  subst j
  change R (bm1 α 0^0*(aHr α).raw h a b c d)∈V
  rw[pow_zero,one_mul]
  exact aKV _ _ _ _ _ hy hh
 have top:=m0Y.reduce (h:=h) hk hp ht
 change R (bm1 α 0^0*(aHr α).raw h a b c d)∈V at top
 rwa[pow_zero,one_mul] at top
variable(hr:∀h a b c d,T.Ok 0 a b c d→R ((aHr α).raw h a b c d)∈V)
include hr
theorem bf7(h:ℕ)(ht:T.Ok 0 a b c d)(P:Polynomial k):
  R (cc P*(aHr α).raw h a b c d)∈V:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (hr _ _ _ _ _ ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(β:k)(ht:T.Ok 0 a b c d)(P:Polynomial k):
  R (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   V:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok 0 j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=bf7 hr 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[aHr,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem bfW(β:k){x:Shape}(hx:x∈T.tiles 0)(P:Polynomial k):
  R (aHn α β (monomial x P))∈V:=by
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 hr β (afH.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change R (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
theorem igi(β:k)(hF:F∈axa k T D YB)(P:Polynomial k):
  R (cc P*aHn α β F)∈V:=by
 rw[F.as_sum,map_sum,mul_sum,map_sum]
 refine Submodule.sum_mem _ fun x hx=> ?_
 rw[←aHo (α:=α) (β:=β) P,←map_mul,MvPolynomial.C_mul_monomial]
 exact bfW hr β (aG7.mp hF x hx).1 _
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Exponents of t and the four independent coordinates after expanding U. -/
structure Exp where
 H:ℕ
 B:ℕ
 C:ℕ
 D:ℕ
 F:ℕ
 deriving DecidableEq
def Exp.eval(α:k)(v:Exp):ahI k:=
 aGg α^v.H*xx 0^v.B*xx 1^v.C*xx 2^v.D*xx 3^v.F
abbrev Bag:=List (Exp×ℤ)
def m2I(α:k):Bag→ahI k
 | []=>0
 | (v,r)::us=>(r:ahI k)*v.eval α+m2I α us
def j95(v:Exp)(r:ℤ):Bag→Bag
 | []=>if r=0 then [] else [(v,r)]
 | (w,c)::us=>
  if v=w then
   if r+c=0 then us else (w,r+c)::us
  else (w,c)::j95 v r us
theorem m2J(α:k)(v:Exp)(r:ℤ)(us:Bag):
  m2I α (j95 v r us)=(r:ahI k)*v.eval α+m2I α us:=by
 induction us with
 | nil=>
  rw[j95]
  split
  · subst r;simp
  · rfl
 | cons w us ih=>
  obtain⟨w,c⟩:=w
  rw[j95]
  split
  · subst w
    split
    · rename_i h
      have h':(r:ahI k)+(c:ahI k)=0:=by rw[←Int.cast_add,h,Int.cast_zero]
      rw[m2I,←add_assoc,←add_mul,h',zero_mul,zero_add]
    · rw[m2I,m2I,Int.cast_add];ring
  · rw[m2I,m2I,ih];ring
def Exp.one(x:Exp):Exp:={ x with H:=x.H+1,B:=x.B+1 }
def Exp.two(x:Exp):Exp:={ x with H:=x.H+2,C:=x.C+1 }
def Exp.three(x:Exp):Exp:={ x with H:=x.H+3,D:=x.D+1 }
def Exp.four(x:Exp):Exp:={ x with H:=x.H+4,F:=x.F+1 }
def m2F(m:ℕ)(r:ℤ):ℕ→Exp→Bag→Bag
 | 0,v,u=>if m≤v.H then u else j95 v r u
 | a+1,v,u=>if m≤v.H+a+1 then u else
   m2F m r a v.four (m2F m r a v.three
    (m2F m r a v.two (m2F m r a v.one u)))
theorem m2G(α:k)(v:Exp)(r:ℤ)(us:Bag)(hv:m≤v.H+a):
  aGg α^m∣m2I α us-(m2I α us+(r:ahI k)*aGe α^a*v.eval α):=by
 rw[sub_add_eq_sub_sub,sub_self,zero_sub]
 rw[show -((r:ahI k)*aGe α^a*v.eval α)=(-1)*((r:ahI k)*aGe α^a*v.eval α) by ring]
 refine dvd_mul_of_dvd_right ?_ _
 refine(pow_dvd_pow _ hv).trans ?_
 rw[pow_add]
 have hv':aGg α^v.H∣v.eval α:=by
  unfold Exp.eval
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _
 rw[mul_comm _ (v.eval α)]
 exact mul_dvd_mul hv' (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (adO α).first _) _)
theorem m2H(α:k)(m:ℕ)(r:ℤ)(a:ℕ)(v:Exp)(us:Bag):
  aGg α^m∣m2I α (m2F m r a v us) -
   (m2I α us+(r:ahI k)*aGe α^a*v.eval α):=by
 induction a generalizing v us with
 | zero=>
  rw[m2F]
  split
  · exact m2G _ _ _ _ (by omega)
  · rw[m2J,pow_zero,mul_one,add_comm,sub_self]
    exact dvd_zero _
 | succ a ih=>
  rw[m2F]
  split
  · exact m2G _ _ _ _ (by omega)
  let u:=m2F m r a v.one us
  let v':=m2F m r a v.two u
  let w:=m2F m r a v.three v'
  have h:=dvd_add (dvd_add (ih v.one us) (ih v.two u))
   (dvd_add (ih v.three v') (ih v.four w))
  have e:aGe α*v.eval α=v.one.eval α+v.two.eval α +
    v.three.eval α+v.four.eval α:=by
   simp only[aGe,Exp.one,Exp.two,Exp.three,Exp.four,Exp.eval,pow_add]
   ring
  rw[pow_succ,←mul_assoc (r:ahI k) (aGe α^a) (aGe α),mul_assoc _ (aGe α),e]
  convert h using 1
  dsimp only[u,v',w]
  ring
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure hOb where
 n:ℤ
 h:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 d:ℕ
structure Rule where
 ell:ℕ
 z:ℕ
 q:ℕ
 i:ℕ
 j:ℕ
 k:ℕ
 w:ℕ
 e:ℕ
 p:ℕ
 r:ℕ
 deriving DecidableEq
def Rule.degree(u:Rule):=1+(u.q)+u.i+u.j+u.k
def Rule.weight(u:Rule):=u.i+2*u.j+3*u.k+u.w
def Rule.order(u:Rule):=4-u.z+u.q+u.ell
def m4H(α:k)(p:hOb):Stream k:=
 (p.n:Stream k)*atom α 0 p.h p.a p.b p.c p.d
def dK9(α:k):List hOb→ Stream k
 | []=>0
 | t :: ts=>m4H α t+dK9 α ts
def good(u:Rule)(v:hOb):Prop:=
 v.a+v.b+v.c+v.d≤u.degree∧v.b+2*v.c+3*v.d≤u.weight ∧
  v.d≤u.k+u.e∧v.c+v.d≤u.j+u.k+u.p∧v.c+2*v.d≤u.j+2*u.k+u.r
instance (u:Rule) (v:hOb):Decidable (good u v):=by unfold good;infer_instance
/-- Simultaneous correction for the ordinary and derivative parts.  Term
    order first increases weighted degree, then the secondary weight c+2d. -/
def Rule.gW(u:Rule):=u.i+2*u.j+3*u.k+(u.w-5)
def Rule.gP(u:Rule):=u.j+u.k+(u.p-3)
def Rule.gR(u:Rule):=u.j+2*u.k+(u.r-4)
def after(u:Rule)(t:hOb):Prop:=
 t.a+t.b+t.c+t.d=u.q+u.i+u.j+u.k ∧
 u.i+2*u.j+3*u.k≤t.b+2*t.c+3*t.d ∧
 (u.i+2*u.j+3*u.k=t.b+2*t.c+3*t.d→u.j+2*u.k<t.c+2*t.d) ∧
 t.b+2*t.c+3*t.d≤u.gW∧t.c+t.d≤u.gP∧t.c+2*t.d≤u.gR
instance (u:Rule) (v:hOb):Decidable (after u v):=by unfold after;infer_instance
def m4F(m t j:ℕ):List hOb→Bag→Bag
 | [],u=>u
 | v::vs,u=>m2F m (v.n*(-1)^v.c) v.a ⟨v.h+t,v.b,v.c,v.d,j⟩ (m4F m t j vs u)
theorem m4G(α:k)(y:ahI k)(m t j:ℕ)(ts:List hOb)(vs:Bag):
  aGg α^m∣m2I α (m4F m t j ts vs) -
   (aGg α^t*xx 3^j*dK9 α ts y+m2I α vs):=by
 induction ts with
 | nil=>
  rw[m4F,dK9,Pi.zero_apply,mul_zero,zero_add,sub_self]
  exact dvd_zero _
 | cons v ts ih=>
  have h:=dvd_add (m2H α m (v.n*(-1)^v.c) v.a ⟨v.h+t,v.b,v.c,v.d,j⟩ (m4F m t j ts vs)) ih
  rw[m4F,dK9,Pi.add_apply,m4H,Pi.mul_apply,Pi.intCast_apply]
  convert h using 1
  simp only[atom,aHr,Jet.raw,Exp.eval,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_zero,one_mul,pow_add]
  ring
theorem m4I{g:ℕ}{x:Stream k}(hx:Pack α q g w l p r n x)(i:ℤ):
  Pack α q g w l p r n ((i:Stream k)*x):=by
 have pos (j:ℕ):Pack α q g w l p r n ((j:Stream k)*x):=by
  induction j with
  | zero=>rw[Nat.cast_zero,zero_mul];exact .zero
  | succ j ih=>rw[Nat.cast_succ,add_mul,one_mul];exact .add ih hx
 cases i with
 | ofNat j=>change Pack α q g w l p r n (((j:ℤ):Stream k)*x);rw[Int.cast_natCast];exact pos j
 | negSucc j=>
  have h:=Pack.sub Pack.zero (pos (j+1))
  rw[Int.cast_negSucc];convert h using 1;ring
theorem m4J(α:k)(u:Rule)(ts:List hOb)(h:∀t∈ts,good u t):
  Pack α u.degree u.degree u.weight (u.k+u.e) (u.j+u.k+u.p) (u.j+2*u.k+u.r) 1 (dK9 α ts):=by
 induction ts with
 | nil=>exact .zero
 | cons v ts ih=>
  refine .add (m4I ?_ v.n) (ih (fun t ht=>h t (List.mem_cons_of_mem _ ht)))
  obtain⟨a,b,c,d,e⟩:=h v (List.mem_cons_self)
  exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by decide)
def m4K(u:Rule):hOb:=⟨1,4-u.z,u.q,u.i,u.j,u.k⟩
def aNM(u:Rule)(rs ts:List hOb):Prop:=
 m4F u.order 0 1 (m4K u::ts) (m4F u.order 0 0 rs [])=[] ∧
 m4F u.order 6 0 (m4K u::ts) []=[]
instance (u:Rule) (r t:List hOb):Decidable (aNM u r t):=by
 unfold aNM
 infer_instance
def Witness(α:k)(u:Rule):Prop:=
 ∃(x:Stream k) (ts:List hOb),(∀t∈ts,after u t) ∧
  (∀y:ahI k,aGg α^u.order∣x (aGg α^5*y)) ∧
  Pack α u.degree u.degree u.weight (u.k+u.e) (u.j+u.k+u.p) (u.j+2*u.k+u.r) 1
   (atom α 1 (4-u.z) u.q u.i u.j u.k+bm1 α*dK9 α ts-x)
theorem m2c(α:k)(u:Rule)(rs ts:List hOb)
  (hr:∀t∈rs,good u t)(ht:∀t∈ts,after u t)(hc:aNM u rs ts):Witness α u:=by
 let v:=m4K u::ts
 have ha:bm1 α*dK9 α v =
   atom α 1 (4-u.z) u.q u.i u.j u.k+bm1 α*dK9 α ts:=by
  ext1 y
  simp[v,dK9,m4H,m4K,atom,mul_add]
 refine⟨bm1 α*dK9 α v+dK9 α rs,ts,ht, ?_, ?_⟩
 · intro y
   let yt:=aGg α^5*y
   obtain⟨h₀,h₁⟩:=hc
   have h:=m4G α yt u.order 0 1 v (m4F u.order 0 0 rs [])
   have b:=m4G α yt u.order 0 0 rs []
   have t:=m4G α yt u.order 6 0 v []
   change m4F u.order 0 1 v _=[] at h₀
   change m4F u.order 6 0 v []=[] at h₁
   rw[h₀,m2I] at h
   rw[h₁,m2I] at t
   rw[m2I] at b
   have res:=dvd_add (dvd_add h b) (dvd_mul_of_dvd_left t y)
   refine dvd_neg.mp ?_
   change aGg α^u.order∣ -(bm1 α yt*dK9 α v yt+dK9 α rs yt)
   convert res using 1
   simp only[bm1,yt,pow_zero,pow_one]
   ring
 · rw[←ha,show bm1 α*dK9 α v-(bm1 α*dK9 α v+dK9 α rs)=0-dK9 α rs by ring]
   exact .sub .zero (m4J α u rs hr)
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def m1G:Rule:=⟨0,4,0,0,0,0,0,0,0,0⟩
def core0:List hOb:=[]
def m1q:List hOb:=[]
theorem m1W(α:k):Witness α m1G:=
 m2c α m1G core0 m1q Kq Kq Kq
def m1H:Rule:=⟨6,3,4,3,0,0,6,2,4,5⟩
def m09:List hOb:=[⟨-1,3,0,7,1,0⟩,⟨1,2,0,8,0,0⟩,⟨6,3,1,5,2,0⟩,⟨-1,3,1,6,0,1⟩,⟨-4,2,1,6,1,0⟩,⟨-3,1,1,7,0,0⟩,⟨-12,3,2,3,3,0⟩,⟨3,3,2,4,1,1⟩,⟨3,2,2,4,2,0⟩,⟨3,2,2,5,0,1⟩,⟨15,1,2,5,1,0⟩,⟨2,0,2,6,0,0⟩,⟨7,3,3,1,4,0⟩,⟨3,3,3,2,2,1⟩,⟨5,2,3,2,3,0⟩,⟨-3,3,3,3,0,2⟩,⟨-12,2,3,3,1,1⟩,⟨-24,1,3,3,2,0⟩,⟨-5,1,3,4,0,1⟩,⟨-9,0,3,4,1,0⟩,⟨-5,3,4,0,3,1⟩,⟨-2,2,4,0,4,0⟩,⟨3,3,4,1,1,2⟩,⟨3,2,4,1,2,1⟩,⟨9,1,4,1,3,0⟩,⟨6,2,4,2,0,2⟩,⟨18,1,4,2,1,1⟩,⟨12,0,4,2,2,0⟩,⟨2,0,4,3,0,1⟩,⟨-3,2,5,0,1,2⟩,⟨-6,1,5,0,2,1⟩,⟨-2,0,5,0,3,0⟩,⟨-3,1,5,1,0,2⟩,⟨-6,0,5,1,1,1⟩]
def m1r:List hOb:=[⟨-2,2,3,4,0,0⟩,⟨3,2,4,2,1,0⟩]
theorem m1X(α:k):Witness α m1H:=
 m2c α m1H m09 m1r Kq Kq Kq
def m1O:Rule:=⟨5,4,5,0,1,0,7,3,3,5⟩
def m1i:List hOb:=[⟨-11,3,0,5,2,0⟩,⟨11,3,0,6,0,1⟩,⟨11,2,0,6,1,0⟩,⟨40,3,1,3,3,0⟩,⟨-40,3,1,4,1,1⟩,⟨-25,2,1,4,2,0⟩,⟨-26,2,1,5,0,1⟩,⟨-26,1,1,5,1,0⟩,⟨-30,3,2,1,4,0⟩,⟨10,3,2,2,2,1⟩,⟨-10,2,2,2,3,0⟩,⟨20,3,2,3,0,2⟩,⟨100,2,2,3,1,1⟩,⟨80,1,2,3,2,0⟩,⟨15,1,2,4,0,1⟩,⟨15,0,2,4,1,0⟩,⟨20,3,3,0,3,1⟩,⟨10,2,3,0,4,0⟩,⟨-20,3,3,1,1,2⟩,⟨-40,2,3,1,2,1⟩,⟨-40,1,3,1,3,0⟩,⟨-40,2,3,2,0,2⟩,⟨-80,1,3,2,1,1⟩,⟨-40,0,3,2,2,0⟩,⟨20,2,4,0,1,2⟩,⟨30,1,4,0,2,1⟩,⟨10,0,4,0,3,0⟩,⟨15,1,4,1,0,2⟩,⟨20,0,4,1,1,1⟩,⟨1,0,5,0,0,2⟩]
def m1y:List hOb:=[⟨-5,2,4,1,0,1⟩,⟨-5,1,4,1,1,0⟩,⟨1,1,5,0,0,1⟩]
theorem m14(α:k):Witness α m1O:=
 m2c α m1O m1i m1y Kq Kq Kq
def m1P:Rule:=⟨6,2,3,4,0,0,5,3,4,6⟩
def m1j:List hOb:=[⟨2,3,0,7,1,0⟩,⟨-2,2,0,8,0,0⟩,⟨-6,3,1,5,2,0⟩,⟨-5,3,1,6,0,1⟩,⟨3,2,1,6,1,0⟩,⟨5,1,1,7,0,0⟩,⟨24,3,2,4,1,1⟩,⟨6,2,2,4,2,0⟩,⟨6,2,2,5,0,1⟩,⟨-12,1,2,5,1,0⟩,⟨-3,0,2,6,0,0⟩,⟨7,3,3,1,4,0⟩,⟨-24,3,3,2,2,1⟩,⟨-4,2,3,2,3,0⟩,⟨-9,3,3,3,0,2⟩,⟨-30,2,3,3,1,1⟩,⟨-3,1,3,3,2,0⟩,⟨4,1,3,4,0,1⟩,⟨6,0,3,4,1,0⟩,⟨-4,3,4,0,3,1⟩,⟨-3,2,4,0,4,0⟩,⟨18,3,4,1,1,2⟩,⟨24,2,4,1,2,1⟩,⟨10,1,4,1,3,0⟩,⟨9,2,4,2,0,2⟩,⟨6,1,4,2,1,1⟩,⟨3,0,4,2,2,0⟩,⟨-4,0,4,3,0,1⟩,⟨-3,3,5,0,0,3⟩,⟨-9,2,5,0,1,2⟩,⟨-9,1,5,0,2,1⟩,⟨-3,0,5,0,3,0⟩]
def m1z:List hOb:=[]
theorem m15(α:k):Witness α m1P:=
 m2c α m1P m1j m1z Kq Kq Kq
def m1Q:Rule:=⟨6,2,3,0,4,0,6,4,3,4⟩
def m1k:List hOb:=[⟨-3,4,0,3,4,1⟩,⟨6,4,0,4,2,2⟩,⟨6,3,0,4,3,1⟩,⟨-3,4,0,5,0,3⟩,⟨-6,3,0,5,1,2⟩,⟨-3,2,0,5,2,1⟩,⟨1,4,1,0,7,0⟩,⟨3,4,1,1,5,1⟩,⟨-3,3,1,1,6,0⟩,⟨-9,4,1,2,3,2⟩,⟨-3,3,1,2,4,1⟩,⟨3,2,1,2,5,0⟩,⟨5,4,1,3,1,3⟩,⟨-3,3,1,3,2,2⟩,⟨-9,2,1,3,3,1⟩,⟨-1,1,1,3,4,0⟩,⟨9,3,1,4,0,3⟩,⟨18,2,1,4,1,2⟩,⟨9,1,1,4,2,1⟩,⟨-3,4,2,0,4,2⟩,⟨3,2,2,0,6,0⟩,⟨6,4,2,1,2,3⟩,⟨18,3,2,1,3,2⟩,⟨4,2,2,1,4,1⟩,⟨-4,1,2,1,5,0⟩,⟨-3,4,2,2,0,4⟩,⟨-18,3,2,2,1,3⟩,⟨-15,2,2,2,2,2⟩,⟨-3,1,2,2,3,1⟩,⟨1,0,2,2,4,0⟩,⟨-9,2,2,3,0,3⟩,⟨-18,1,2,3,1,2⟩,⟨-6,0,2,3,2,1⟩,⟨-6,3,3,0,2,3⟩,⟨-9,2,3,0,3,2⟩,⟨1,1,3,0,4,1⟩,⟨2,0,3,0,5,0⟩,⟨6,3,3,1,0,4⟩,⟨21,2,3,1,1,3⟩,⟨21,1,3,1,2,2⟩,⟨3,0,3,1,3,1⟩,⟨3,1,3,2,0,3⟩,⟨6,0,3,2,1,2⟩,⟨-3,2,4,0,0,4⟩,⟨-8,1,4,0,1,3⟩,⟨-6,0,4,0,2,2⟩]
def m1A:List hOb:=[⟨-2,3,2,1,4,0⟩,⟨3,3,2,2,2,1⟩]
theorem m16(α:k):Witness α m1Q:=
 m2c α m1Q m1k m1A Kq Kq Kq
def m1R:Rule:=⟨3,4,4,3,0,0,5,2,4,4⟩
def m1l:List hOb:=[⟨1,1,0,8,0,0⟩,⟨-6,1,1,6,1,0⟩,⟨-1,0,1,7,0,0⟩,⟨8,1,2,4,2,0⟩,⟨7,1,2,5,0,1⟩,⟨5,0,2,5,1,0⟩,⟨2,1,3,2,3,0⟩,⟨-25,1,3,3,1,1⟩,⟨-4,0,3,3,2,0⟩,⟨-6,0,3,4,0,1⟩,⟨-2,1,4,0,4,0⟩,⟨15,1,4,1,2,1⟩,⟨-3,0,4,1,3,0⟩,⟨17,0,4,2,1,1⟩,⟨-5,0,5,0,2,1⟩,⟨4,0,5,1,0,2⟩]
def m1B:List hOb:=[]
theorem m17(α:k):Witness α m1R:=
 m2c α m1R m1l m1B Kq Kq Kq
def m1S:Rule:=⟨5,3,4,5,0,0,5,2,5,5⟩
def m1m:List hOb:=[⟨-3,2,0,10,0,0⟩,⟨17,2,1,8,1,0⟩,⟨7,1,1,9,0,0⟩,⟨-27,2,2,6,2,0⟩,⟨-12,2,2,7,0,1⟩,⟨-33,1,2,7,1,0⟩,⟨-4,0,2,8,0,0⟩,⟨6,2,3,4,3,0⟩,⟨45,2,3,5,1,1⟩,⟨36,1,3,5,2,0⟩,⟨24,1,3,6,0,1⟩,⟨15,0,3,6,1,0⟩,⟨10,2,4,2,4,0⟩,⟨-48,2,4,3,2,1⟩,⟨5,1,4,3,3,0⟩,⟨-66,1,4,4,1,1⟩,⟨-9,0,4,4,2,0⟩,⟨-11,0,4,5,0,1⟩,⟨-3,2,5,0,5,0⟩,⟨15,2,5,1,3,1⟩,⟨-9,1,5,1,4,0⟩,⟨42,1,5,2,2,1⟩,⟨-5,0,5,2,3,0⟩,⟨-6,1,5,3,0,2⟩,⟨21,0,5,3,1,1⟩,⟨-6,1,6,0,3,1⟩,⟨6,1,6,1,1,2⟩,⟨-6,0,6,1,2,1⟩,⟨6,0,6,2,0,2⟩]
def m1C:List hOb:=[]
theorem m18(α:k):Witness α m1S:=
 m2c α m1S m1m m1C Kq Kq Kq
def m1T:Rule:=⟨8,3,3,0,3,0,8,4,4,6⟩
def m1n:List hOb:=[⟨1,5,0,0,7,0⟩,⟨-3,5,0,1,5,1⟩,⟨-4,4,0,1,6,0⟩,⟨3,5,0,2,3,2⟩,⟨9,4,0,2,4,1⟩,⟨6,3,0,2,5,0⟩,⟨-1,5,0,3,1,3⟩,⟨-6,4,0,3,2,2⟩,⟨-10,3,0,3,3,1⟩,⟨-3,2,0,3,4,0⟩,⟨1,4,0,4,0,3⟩,⟨3,3,0,4,1,2⟩,⟨3,2,0,4,2,1⟩,⟨3,4,1,0,5,1⟩,⟨4,3,1,0,6,0⟩,⟨-6,4,1,1,3,2⟩,⟨-21,3,1,1,4,1⟩,⟨-9,2,1,1,5,0⟩,⟨3,4,1,2,1,3⟩,⟨24,3,1,2,2,2⟩,⟨24,2,1,2,3,1⟩,⟨6,1,1,2,4,0⟩,⟨-4,3,1,3,0,3⟩,⟨-12,2,1,3,1,2⟩,⟨-6,1,1,3,2,1⟩,⟨3,3,2,0,3,2⟩,⟨12,2,2,0,4,1⟩,⟨3,1,2,0,5,0⟩,⟨-3,3,2,1,1,3⟩,⟨-27,2,2,1,2,2⟩,⟨-21,1,2,1,3,1⟩,⟨-3,0,2,1,4,0⟩,⟨6,2,2,2,0,3⟩,⟨18,1,2,2,1,2⟩,⟨3,0,2,2,2,1⟩,⟨4,2,3,0,1,3⟩,⟨6,1,3,0,2,2⟩,⟨7,0,3,0,3,1⟩,⟨-4,1,3,1,0,3⟩,⟨-9,0,3,1,1,2⟩,⟨1,0,4,0,0,3⟩]
def m1D:List hOb:=[⟨-1,4,0,3,3,0⟩,⟨-3,4,1,1,4,0⟩,⟨6,4,1,2,2,1⟩,⟨3,3,1,2,3,0⟩,⟨3,3,2,0,4,0⟩,⟨-9,3,2,1,2,1⟩,⟨-3,2,2,1,3,0⟩,⟨3,3,3,0,1,2⟩,⟨3,2,3,0,2,1⟩]
theorem m19(α:k):Witness α m1T:=
 m2c α m1T m1n m1D Kq Kq Kq
def m1U:Rule:=⟨6,2,5,3,0,0,6,2,3,4⟩
def m1o:List hOb:=[⟨-2,4,0,9,0,0⟩,⟨9,4,1,7,1,0⟩,⟨9,3,1,8,0,0⟩,⟨-12,4,2,5,2,0⟩,⟨-3,4,2,6,0,1⟩,⟨-36,3,2,6,1,0⟩,⟨-15,2,2,7,0,0⟩,⟨5,4,3,3,3,0⟩,⟨6,4,3,4,1,1⟩,⟨39,3,3,4,2,0⟩,⟨12,3,3,5,0,1⟩,⟨54,2,3,5,1,0⟩,⟨10,1,3,6,0,0⟩,⟨-3,4,4,2,2,1⟩,⟨-12,3,4,2,3,0⟩,⟨-18,3,4,3,1,1⟩,⟨-45,2,4,3,2,0⟩,⟨-20,2,4,4,0,1⟩,⟨-34,1,4,4,1,0⟩,⟨-2,0,4,5,0,0⟩,⟨6,3,5,1,2,1⟩,⟨9,2,5,1,3,0⟩,⟨18,2,5,2,1,1⟩,⟨21,1,5,2,2,0⟩,⟨13,1,5,3,0,1⟩,⟨8,0,5,3,1,0⟩,⟨-3,2,6,0,2,1⟩,⟨-2,1,6,0,3,0⟩,⟨-6,1,6,1,1,1⟩,⟨-3,0,6,1,2,0⟩,⟨-3,0,6,2,0,1⟩]
def m1E:List hOb:=[⟨-2,3,4,4,0,0⟩]
theorem m2a(α:k):Witness α m1U:=
 m2c α m1U m1o m1E Kq Kq Kq
def m1V:Rule:=⟨7,4,6,3,0,0,7,3,4,6⟩
def m1p:List hOb:=[⟨4,3,0,10,0,0⟩,⟨-27,3,1,8,1,0⟩,⟨-13,2,1,9,0,0⟩,⟨66,3,2,6,2,0⟩,⟨11,3,2,7,0,1⟩,⟨73,2,2,7,1,0⟩,⟨14,1,2,8,0,0⟩,⟨-68,3,3,4,3,0⟩,⟨-51,3,3,5,1,1⟩,⟨-141,2,3,5,2,0⟩,⟨-26,2,3,6,0,1⟩,⟨-61,1,3,6,1,0⟩,⟨-5,0,3,7,0,0⟩,⟨24,3,4,2,4,0⟩,⟨72,3,4,3,2,1⟩,⟨104,2,4,3,3,0⟩,⟨9,3,4,4,0,2⟩,⟨93,2,4,4,1,1⟩,⟨84,1,4,4,2,0⟩,⟨15,1,4,5,0,1⟩,⟨15,0,4,5,1,0⟩,⟨-29,3,5,1,3,1⟩,⟨-19,2,5,1,4,0⟩,⟨-21,3,5,2,1,2⟩,⟨-87,2,5,2,2,1⟩,⟨-41,1,5,2,3,0⟩,⟨-15,2,5,3,0,2⟩,⟨-30,1,5,3,1,1⟩,⟨-12,0,5,3,2,0⟩,⟨9,3,6,0,2,2⟩,⟨11,2,6,0,3,1⟩,⟨4,1,6,0,4,0⟩,⟨1,3,6,1,0,3⟩,⟨21,2,6,1,1,2⟩,⟨15,1,6,1,2,1⟩,⟨5,0,6,1,3,0⟩,⟨-6,0,6,2,1,1⟩,⟨-1,2,7,0,0,3⟩,⟨3,0,7,1,0,2⟩]
def m1F:List hOb:=[⟨3,2,5,3,1,0⟩,⟨-1,1,5,4,0,0⟩,⟨-3,2,6,2,0,1⟩]
theorem m2b(α:k):Witness α m1V:=
 m2c α m1V m1p m1F Kq Kq Kq
def m1I:Rule:=⟨5,3,4,1,3,0,6,3,3,4⟩
def m1c:List hOb:=[⟨5,3,0,5,4,0⟩,⟨-5,3,0,6,2,1⟩,⟨-5,2,0,6,3,0⟩,⟨-18,3,1,3,5,0⟩,⟨15,3,1,4,3,1⟩,⟨11,2,1,4,4,0⟩,⟨3,3,1,5,1,2⟩,⟨15,2,1,5,2,1⟩,⟨12,1,1,5,3,0⟩,⟨14,3,2,1,6,0⟩,⟨1,3,2,2,4,1⟩,⟨4,2,2,2,5,0⟩,⟨-14,3,2,3,2,2⟩,⟨-46,2,2,3,3,1⟩,⟨-36,1,2,3,4,0⟩,⟨-1,3,2,4,0,3⟩,⟨-9,2,2,4,1,2⟩,⟨-15,1,2,4,2,1⟩,⟨-7,0,2,4,3,0⟩,⟨-11,3,3,0,5,1⟩,⟨-5,2,3,0,6,0⟩,⟨8,3,3,1,3,2⟩,⟨15,2,3,1,4,1⟩,⟨19,1,3,1,5,0⟩,⟨3,3,3,2,1,3⟩,⟨31,2,3,2,2,2⟩,⟨48,1,3,2,3,1⟩,⟨18,0,3,2,4,0⟩,⟨3,2,3,3,0,3⟩,⟨9,1,3,3,1,2⟩,⟨5,0,3,3,2,1⟩,⟨-8,2,4,0,3,2⟩,⟨-16,1,4,0,4,1⟩,⟨-5,0,4,0,5,0⟩,⟨-6,2,4,1,1,3⟩,⟨-20,1,4,1,2,2⟩,⟨-15,0,4,1,3,1⟩,⟨-3,1,4,2,0,3⟩,⟨-3,0,4,2,1,2⟩,⟨3,1,5,0,1,3⟩,⟨3,0,5,0,2,2⟩,⟨1,0,5,1,0,3⟩]
def m1s:List hOb:=[⟨1,2,3,2,3,0⟩]
theorem m1Y(α:k):Witness α m1I:=
 m2c α m1I m1c m1s Kq Kq Kq
def m1J:Rule:=⟨6,4,4,0,4,0,8,4,3,4⟩
def m1d:List hOb:=[⟨-3,4,0,2,7,0⟩,⟨4,4,0,3,5,1⟩,⟨7,3,0,3,6,0⟩,⟨3,4,0,4,3,2⟩,⟨-4,3,0,4,4,1⟩,⟨-5,2,0,4,5,0⟩,⟨-4,4,0,5,1,3⟩,⟨-5,3,0,5,2,2⟩,⟨1,1,0,5,4,0⟩,⟨3,4,1,1,6,1⟩,⟨2,3,1,1,7,0⟩,⟨-4,4,1,2,4,2⟩,⟨-18,3,1,2,5,1⟩,⟨-9,2,1,2,6,0⟩,⟨1,4,1,3,2,3⟩,⟨2,3,1,3,3,2⟩,⟨19,2,1,3,4,1⟩,⟨8,1,1,3,5,0⟩,⟨14,3,1,4,1,3⟩,⟨15,2,1,4,2,2⟩,⟨-1,0,1,4,4,0⟩,⟨3,3,2,0,6,1⟩,⟨-1,2,2,0,7,0⟩,⟨-3,3,2,1,4,2⟩,⟨12,2,2,1,5,1⟩,⟨3,1,2,1,6,0⟩,⟨1,3,2,2,2,3⟩,⟨-8,2,2,2,3,2⟩,⟨-23,1,2,2,4,1⟩,⟨-4,0,2,2,5,0⟩,⟨1,3,2,3,0,4⟩,⟨-18,2,2,3,1,3⟩,⟨-15,1,2,3,2,2⟩,⟨7,2,3,0,4,2⟩,⟨2,1,3,0,5,1⟩,⟨-1,0,3,0,6,0⟩,⟨-5,2,3,1,2,3⟩,⟨-2,1,3,1,3,2⟩,⟨9,0,3,1,4,1⟩,⟨-3,2,3,2,0,4⟩,⟨10,1,3,2,1,3⟩,⟨5,0,3,2,2,2⟩,⟨3,1,4,0,2,3⟩,⟨5,0,4,0,3,2⟩,⟨3,1,4,1,0,4⟩,⟨-2,0,4,1,1,3⟩,⟨-1,0,5,0,0,4⟩]
def m1t:List hOb:=[⟨4,2,2,2,4,0⟩,⟨-4,1,3,1,4,0⟩]
theorem m1Z(α:k):Witness α m1J:=
 m2c α m1J m1d m1t Kq Kq Kq
def m1K:Rule:=⟨5,1,2,1,2,0,5,2,3,4⟩
def m1e:List hOb:=[⟨-1,4,0,2,4,0⟩,⟨2,4,0,3,2,1⟩,⟨2,3,0,3,3,0⟩,⟨-1,4,0,4,0,2⟩,⟨-2,3,0,4,1,1⟩,⟨-1,2,0,4,2,0⟩,⟨1,4,1,0,5,0⟩,⟨-2,4,1,1,3,1⟩,⟨-1,3,1,1,4,0⟩,⟨1,4,1,2,1,2⟩,⟨-2,3,1,2,2,1⟩,⟨-3,2,1,2,3,0⟩,⟨3,3,1,3,0,2⟩,⟨6,2,1,3,1,1⟩,⟨3,1,1,3,2,0⟩,⟨2,3,2,0,3,1⟩,⟨2,2,2,0,4,0⟩,⟨-2,3,2,1,1,2⟩,⟨-1,2,2,1,2,1⟩,⟨-1,1,2,1,3,0⟩,⟨-3,2,2,2,0,2⟩,⟨-6,1,2,2,1,1⟩,⟨-2,0,2,2,2,0⟩,⟨1,2,3,0,1,2⟩,⟨2,1,3,0,2,1⟩,⟨1,0,3,0,3,0⟩,⟨1,1,3,1,0,2⟩,⟨2,0,3,1,1,1⟩]
def m1u:List hOb:=[]
theorem m10(α:k):Witness α m1K:=
 m2c α m1K m1e m1u Kq Kq Kq
def m1L:Rule:=⟨9,3,3,1,3,0,8,4,5,6⟩
def m1f:List hOb:=[⟨1,5,0,1,7,0⟩,⟨-3,5,0,2,5,1⟩,⟨-4,4,0,2,6,0⟩,⟨3,5,0,3,3,2⟩,⟨9,4,0,3,4,1⟩,⟨6,3,0,3,5,0⟩,⟨-1,5,0,4,1,3⟩,⟨-6,4,0,4,2,2⟩,⟨-10,3,0,4,3,1⟩,⟨-3,2,0,4,4,0⟩,⟨1,4,0,5,0,3⟩,⟨3,3,0,5,1,2⟩,⟨3,2,0,5,2,1⟩,⟨-1,5,1,0,6,1⟩,⟨3,5,1,1,4,2⟩,⟨6,4,1,1,5,1⟩,⟨4,3,1,1,6,0⟩,⟨-3,5,1,2,2,3⟩,⟨-12,4,1,2,3,2⟩,⟨-24,3,1,2,4,1⟩,⟨-9,2,1,2,5,0⟩,⟨1,5,1,3,0,4⟩,⟨6,4,1,3,1,3⟩,⟨27,3,1,3,2,2⟩,⟨25,2,1,3,3,1⟩,⟨6,1,1,3,4,0⟩,⟨-4,3,1,4,0,3⟩,⟨-12,2,1,4,1,2⟩,⟨-6,1,1,4,2,1⟩,⟨-3,4,2,0,4,2⟩,⟨-3,2,2,0,6,0⟩,⟨6,4,2,1,2,3⟩,⟨13,3,2,1,3,2⟩,⟨20,2,2,1,4,1⟩,⟨6,1,2,1,5,0⟩,⟨-3,4,2,2,0,4⟩,⟨-15,3,2,2,1,3⟩,⟨-33,2,2,2,2,2⟩,⟨-26,1,2,2,3,1⟩,⟨-3,0,2,2,4,0⟩,⟨6,2,2,3,0,3⟩,⟨15,1,2,3,1,2⟩,⟨3,0,2,3,2,1⟩,⟨-3,3,3,0,2,3⟩,⟨-7,2,3,0,3,2⟩,⟨-2,1,3,0,4,1⟩,⟨-3,0,3,0,5,0⟩,⟨3,3,3,1,0,4⟩,⟨13,2,3,1,1,3⟩,⟨15,1,3,1,2,2⟩,⟨11,0,3,1,3,1⟩,⟨-4,1,3,2,0,3⟩,⟨-6,0,3,2,1,2⟩,⟨-1,2,4,0,0,4⟩,⟨-3,1,4,0,1,3⟩,⟨-3,0,4,0,2,2⟩,⟨1,0,4,1,0,3⟩]
def m1v:List hOb:=[⟨-1,4,0,4,3,0⟩,⟨-3,4,1,2,4,0⟩,⟨6,4,1,3,2,1⟩,⟨3,3,1,3,3,0⟩,⟨3,4,2,0,5,0⟩,⟨-2,4,2,1,3,1⟩,⟨3,3,2,1,4,0⟩,⟨-3,4,2,2,1,2⟩,⟨-9,3,2,2,2,1⟩,⟨-3,2,2,2,3,0⟩,⟨-1,3,3,0,3,1⟩,⟨3,3,3,1,1,2⟩,⟨3,2,3,1,2,1⟩]
theorem m11(α:k):Witness α m1L:=
 m2c α m1L m1f m1v Kq Kq Kq
def m1M:Rule:=⟨3,4,4,0,0,0,6,2,3,4⟩
def m1g:List hOb:=[⟨2,2,0,4,1,0⟩,⟨-2,1,0,5,0,0⟩,⟨-5,2,1,2,2,0⟩,⟨-3,2,1,3,0,1⟩,⟨5,1,1,3,1,0⟩,⟨2,0,1,4,0,0⟩,⟨-2,2,2,0,3,0⟩,⟨14,2,2,1,1,1⟩,⟨2,1,2,1,2,0⟩,⟨-5,1,2,2,0,1⟩,⟨-5,0,2,2,1,0⟩,⟨-5,2,3,0,0,2⟩,⟨-4,1,3,0,1,1⟩,⟨-2,0,3,0,2,0⟩,⟨6,0,3,1,0,1⟩]
def m1w:List hOb:=[⟨-3,1,3,1,0,0⟩]
theorem m12(α:k):Witness α m1M:=
 m2c α m1M m1g m1w Kq Kq Kq
def m1N:Rule:=⟨4,3,4,3,0,0,5,1,4,4⟩
def m1h:List hOb:=[⟨-3,2,0,8,0,0⟩,⟨17,2,1,6,1,0⟩,⟨7,1,1,7,0,0⟩,⟨-30,2,2,4,2,0⟩,⟨-6,2,2,5,0,1⟩,⟨-33,1,2,5,1,0⟩,⟨-4,0,2,6,0,0⟩,⟨18,2,3,2,3,0⟩,⟨15,2,3,3,1,1⟩,⟨42,1,3,3,2,0⟩,⟨12,1,3,4,0,1⟩,⟨15,0,3,4,1,0⟩,⟨-2,2,4,0,4,0⟩,⟨-9,2,4,1,2,1⟩,⟨-13,1,4,1,3,0⟩,⟨-18,1,4,2,1,1⟩,⟨-12,0,4,2,2,0⟩,⟨-5,0,4,3,0,1⟩,⟨3,1,5,0,2,1⟩,⟨1,0,5,0,3,0⟩,⟨3,0,5,1,1,1⟩]
def m1x:List hOb:=[]
theorem m13(α:k):Witness α m1N:=
 m2c α m1N m1h m1x Kq Kq Kq
def m08:List Rule:=[m1G,m1H,m1O,m1P,m1Q,m1R,m1S,m1T,m1U,m1V,m1I,m1J,m1K,m1L,m1M,m1N]
theorem m00(α:k){u:Rule}(h:u∈m08):Witness α u:=by
 simp only[m08,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact m1W α
 · exact m1X α
 · exact m14 α
 · exact m15 α
 · exact m16 α
 · exact m17 α
 · exact m18 α
 · exact m19 α
 · exact m2a α
 · exact m2b α
 · exact m1Y α
 · exact m1Z α
 · exact m10 α
 · exact m11 α
 · exact m12 α
 · exact m13 α
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open asd.aQA
variable{V:Submodule k (Mix.Stream k)}{o:ℕ}
def hHr(α:k)(u:Rule)(o a b c d w p r:ℕ)(V:Submodule k (Mix.Stream k)):Prop:=
 ∀h' a' b' c' d',a'+b'+c'+d'=u.q+o+u.i+u.j+u.k+(a+b+c+d)→ o≤a' →
  u.i+2*u.j+3*u.k+(b+2*c+3*d)≤b'+2*c'+3*d' →
  (u.i+2*u.j+3*u.k+(b+2*c+3*d)=b'+2*c'+3*d'→u.j+2*u.k+(c+2*d)<c'+2*d') →
  b'+2*c'+3*d'≤u.gW+w→c'+d'≤u.gP+p→c'+2*d'≤u.gR+r →
  atom α 1 h' a' b' c' d'∈V
theorem m47{x:Mix.Stream k}(n:ℤ)(hx:x∈V):(n:Mix.Stream k)*x∈V:=by
 rw[←zsmul_eq_mul]
 exact V.toAddSubgroup.zsmul_mem hx n
theorem m48{u:Rule}{t:hOb}(ht:after u t)
  (hm:(aHr α).m40 (b+2*c+3*d) w (c+2*d) l p r F)
  (hLi:hHr α u o a b c d w p r V):
  bm1 α*m4H α t*atom α 0 0 o 0 0 0*block (a+b+c+d) F∈V:=by
 let A:=atom α 0 0 0 t.b t.c t.d
 let Y₀:=V.comap (LinearMap.mulLeft k A)
 have hb:atom α 1 t.h (t.a+o) 0 0 0*block (a+b+c+d) F∈Y₀:=by
  refine m45 hm ?_
  intro h' a' b' c' d' hn hw hl he hd hp hr
  change A*_∈V
  unfold A
  rw[m41,zero_add,zero_add,zero_add]
  obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=ht
  exact hLi _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 change A*_∈V at hb
 unfold A at hb
 rw[←mul_assoc,m41,zero_add,zero_add,zero_add,Nat.add_zero,Nat.add_zero,Nat.add_zero] at hb
 have hA:bm1 α*atom α 0 t.h t.a t.b t.c t.d=atom α 1 t.h t.a t.b t.c t.d:=by
  ext1 y
  simp[atom]
 rw[m4H,mul_left_comm,hA,mul_assoc (t.n:Mix.Stream k),m41,Nat.add_zero,Nat.add_zero,
  Nat.add_zero,Nat.add_zero,Nat.add_zero,mul_assoc (t.n:Mix.Stream k)]
 exact m47 _ hb
theorem next_mem{u:Rule}{ts:List hOb}(ht:∀t∈ts,after u t)
  (hm:(aHr α).m40 (b+2*c+3*d) w (c+2*d) l p r F)
  (hLi:hHr α u o a b c d w p r V):
  bm1 α*dK9 α ts*atom α 0 0 o 0 0 0*block (a+b+c+d) F∈V:=by
 induction ts with
 | nil=>rw[dK9,mul_zero,zero_mul,zero_mul];exact V.zero_mem
 | cons t ts ih=>
  rw[dK9,mul_add,add_mul,add_mul]
  exact V.add_mem (m48 (ht _ List.mem_cons_self) hm hLi)
   (ih (fun v hv=>ht v (List.mem_cons_of_mem _ hv)))
/-- Lift a homogeneous correction by a certificate at the first derivative slot. -/
theorem m49{u:Rule}(hu:Witness α u)(hf:aGg α^s∣F)
  (hp:Pack α q q w l p r 1 (block q F))
  (next:∀ts:List hOb,(∀t∈ts,after u t) →
    bm1 α*dK9 α ts*atom α 0 0 o 0 0 0*block q F∈V)
  (ht:158≤u.order+o+s)
  (kill:∀x:Mix.Stream k,(∀y:ahI k,aGg α^158∣x (aGg α^5*y))→x∈V)
  (low:∀x,Pack α (u.degree+o+q) (u.degree+q) (u.weight+w)
    (u.k+u.e+l) (u.j+u.k+u.p+p) (u.j+2*u.k+u.r+r) 1 x→x∈V):
  atom α 1 (4-u.z) (u.q+o) u.i u.j u.k*block q F∈V:=by
 obtain⟨x,ts,hg,hx,he⟩:=hu
 have ha:Pack α o 0 0 0 0 0 1 (atom α 0 0 o 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
 have hc:=low _ (((he.mul ha).mul hp).mono le_rfl (by omega) (by omega) (by omega)
  (by omega) (by omega) (by decide))
 have hd:x*atom α 0 0 o 0 0 0*block q F∈V:=by
  apply kill
  intro y
  refine(pow_dvd_pow _ ht).trans ?_
  rw[Pi.mul_apply,Pi.mul_apply,pow_add,pow_add]
  refine mul_dvd_mul (mul_dvd_mul (hx y) ?_) (m44 hf _)
  rw[atom,Jet.raw]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (adO α).first _) _) _) _) _) _
 rw[sub_mul,sub_mul,add_mul,add_mul,m41] at hc
 simpa only[Nat.add_zero,sub_add_cancel,add_sub_cancel_right] using V.sub_mem (V.add_mem hc hd) (next ts hg)
theorem advance{u:Rule}(hu:Witness α u)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:s=m0h a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))
  (ht:158≤u.order+o+(a+s+h))
  (kill:∀x:Mix.Stream k,(∀y:ahI k,aGg α^158∣x (aGg α^5*y))→x∈V)
  (low:∀x,Pack α (u.degree+o+(a+b+c+d)) (u.degree+(a+b+c+d))
   (u.weight+w) (u.k+u.e+l) (u.j+u.k+u.p+p) (u.j+2*u.k+u.r+r) 1 x→x∈V)
  (hLi:hHr α u o a b c d w p r V):
  atom α 1 (4-u.z+h) (u.q+o+a) (u.i+b) (u.j+c) (u.k+d)∈V:=by
 obtain⟨F,hF,hn⟩:=buy α hw hd hc hr hg h
 have hg₀:(aHr α).m40 (b+2*c+3*d) w (c+2*d) l p r ((aHr α).raw h a b c d):=
  .base _ _ _ _ _ le_rfl hw (by omega) hd hc hr
 have hm:=(hn.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add hg₀
 rw[sub_add_cancel] at hm
 have he:=m49 hu hF (m46 (q:=a+b+c+d) hm) (fun _ hs=>next_mem hs hm hLi) ht kill low
 let A:=atom α 0 0 0 u.i u.j u.k
 let T:=V.comap (LinearMap.mulLeft k A)
 have hz:atom α 1 (4-u.z) (u.q+o) 0 0 0 *
   block (a+b+c+d) (F-(aHr α).raw h a b c d)∈T:=by
  refine m45 hn ?_
  intro h' a' b' c' d' ht' hw' hw'' he' hd' hc' hr'
  change atom α 0 0 0 u.i u.j u.k*_∈V
  rw[m41,zero_add,zero_add,zero_add]
  exact hLi _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
   (by unfold Rule.gW;omega) (by unfold Rule.gP;omega) (by unfold Rule.gR;omega)
 change atom α 0 0 0 u.i u.j u.k*_∈V at hz
 rw[←mul_assoc,m41,zero_add,zero_add,zero_add,Nat.add_zero,Nat.add_zero,Nat.add_zero,
   m43,m42 _ _ _ _ _ _ rfl,mul_sub,m41,Nat.add_zero] at hz
 simpa only[sub_sub_cancel] using V.sub_mem he hz
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Pass where
 u:Rule
 w:ℕ
 l:ℕ
 p:ℕ
 r:ℕ
def m0X(T:m0Y)(p r:ℕ):Prop:= ∃q∈T.m2j,p≤q.1∧r≤q.2
instance (T:m0Y) (p r:ℕ):Decidable (m0X T p r):=by
 unfold m0X
 infer_instance
theorem m01{T:m0Y}(hf:m0X T p r)(hp:c+d≤p)(hr:c+2*d≤r):
  T.bhC 0 c d≠[]:=by
 obtain⟨q,hq,hp',hr'⟩:=hf
 exact List.ne_nil_of_mem (m2d.mpr ⟨hq,by omega,by omega⟩)
def Pass.Ok(x:Pass):Prop:=
 x.u∈m08∧x.w+x.u.weight≤95 ∧
  m0X base (x.p+x.u.j+x.u.k+x.u.p) (x.r+x.u.j+2*x.u.k+x.u.r) ∧
  x.w+x.u.gW≤90 ∧
  m0X (side 158) (x.p+x.u.gP) (x.r+x.u.gR)
instance (x:Pass):Decidable x.Ok:=by unfold Pass.Ok;infer_instance
def m3Y:List Pass:=[
 ⟨m1G,90,21,40,43⟩,
 ⟨m1G,90,22,38,45⟩,
 ⟨m1G,90,23,36,47⟩,
 ⟨m1G,90,25,34,50⟩,
 ⟨m1H,86,21,39,42⟩,
 ⟨m1H,86,22,37,44⟩,
 ⟨m1H,86,23,35,46⟩,
 ⟨m1H,86,25,33,49⟩,
 ⟨m1O,86,20,39,41⟩,
 ⟨m1O,86,21,37,43⟩,
 ⟨m1O,86,22,35,45⟩,
 ⟨m1O,86,24,33,48⟩,
 ⟨m1P,86,20,39,41⟩,
 ⟨m1P,86,21,37,43⟩,
 ⟨m1P,86,22,35,45⟩,
 ⟨m1P,86,24,33,48⟩,
 ⟨m1Q,81,19,36,39⟩,
 ⟨m1Q,81,20,34,41⟩,
 ⟨m1Q,81,21,32,43⟩,
 ⟨m1Q,81,23,30,46⟩,
 ⟨m1R,87,21,39,43⟩,
 ⟨m1R,87,22,37,45⟩,
 ⟨m1R,87,23,35,47⟩,
 ⟨m1R,87,25,33,50⟩,
 ⟨m1S,85,21,38,42⟩,
 ⟨m1S,85,22,36,44⟩,
 ⟨m1S,85,23,34,46⟩,
 ⟨m1S,85,25,32,49⟩,
 ⟨m1T,81,19,36,38⟩,
 ⟨m1T,81,20,34,40⟩,
 ⟨m1T,81,21,32,42⟩,
 ⟨m1T,81,23,30,45⟩,
 ⟨m1U,86,21,40,43⟩,
 ⟨m1U,86,22,38,45⟩,
 ⟨m1U,86,23,36,47⟩,
 ⟨m1U,86,25,34,50⟩,
 ⟨m1V,85,20,39,41⟩,
 ⟨m1V,85,21,37,43⟩,
 ⟨m1V,85,22,35,45⟩,
 ⟨m1V,85,24,33,48⟩,
 ⟨m1I,82,20,37,40⟩,
 ⟨m1I,82,21,35,42⟩,
 ⟨m1I,82,22,33,44⟩,
 ⟨m1I,82,24,31,47⟩,
 ⟨m1J,79,19,36,39⟩,
 ⟨m1J,79,20,34,41⟩,
 ⟨m1J,79,21,32,43⟩,
 ⟨m1J,79,23,30,46⟩,
 ⟨m1K,85,21,38,41⟩,
 ⟨m1K,85,22,36,43⟩,
 ⟨m1K,85,23,34,45⟩,
 ⟨m1K,85,25,32,48⟩,
 ⟨m1L,80,19,35,38⟩,
 ⟨m1L,80,20,33,40⟩,
 ⟨m1L,80,21,31,42⟩,
 ⟨m1L,80,23,29,45⟩,
 ⟨m1M,89,21,40,43⟩,
 ⟨m1M,89,22,38,45⟩,
 ⟨m1M,89,23,36,47⟩,
 ⟨m1M,89,25,34,50⟩,
 ⟨m1N,87,21,39,43⟩,
 ⟨m1N,87,22,37,45⟩,
 ⟨m1N,87,23,35,47⟩,
 ⟨m1N,87,25,33,50⟩]
theorem m3Z:∀x∈m3Y,x.Ok:=by decide+kernel
def m2A(i:ℕ):=m3Y[i]?.getD ⟨m1G,90,21,40,43⟩
theorem ger(i:ℕ):(m2A i).Ok:=by
 unfold m2A
 cases h:m3Y[i]? with
 | none=>exact(by decide+kernel:Pass.Ok ⟨m1G,90,21,40,43⟩)
 | some x=>exact m3Z x (List.mem_of_getElem? h)
def Pass.line(x:Pass)(b c d:ℕ):=
 aQ9 x.w x.l x.p x.r (b-x.u.i) (c-x.u.j) (d-x.u.k)
def Pass.m06(x:Pass)(b c d h:ℕ):Prop:=
 x.u.i≤b∧x.u.j≤c∧x.u.k≤d∧4-x.u.z≤h ∧
 b-x.u.i+2*(c-x.u.j)+3*(d-x.u.k)≤x.w∧d-x.u.k≤x.l ∧
 c-x.u.j+(d-x.u.k)≤x.p∧c-x.u.j+2*(d-x.u.k)≤x.r
instance (x:Pass) (b c d h:ℕ):Decidable (x.m06 b c d h):=by
 unfold Pass.m06
 infer_instance
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure aB3 where
 lo:ℕ
 hi:ℕ
def aB3.Has(x:aB3)(a:ℕ):=x.lo≤a∧a<x.hi
instance (x:aB3) (a:ℕ):Decidable (x.Has a):=by unfold aB3.Has;infer_instance
def aB3.len(x:aB3):=x.hi-x.lo
def band(v:Line)(B n z u:ℕ):aB3:=
 let e:=v.small
 let t:=v.middle+e
 let lo:=max z (max ((u+3*z+3)/4) (max ((u+2*z+2-e)/3)
  (max ((u+z+1-t)/2) (u-v.last))))
 let hi:=min n (min (B-z+1) (min ((3*(B-z)+2-u)/2)
  (min (2*(B-z)+e+1-u) (if u≤B-z+t then n else 0))))
 ⟨lo,hi⟩
theorem m05{v:Line}{B:ℕ}(h:(band v B n z u).Has a):
  a<n∧z≤Line.agE B a∧u≤a+v.aaK (Line.agE B a-z) 0:=by
 simp only[aB3.Has,band,max_le_iff,lt_min_iff] at h
 obtain⟨⟨hz,h₁,h₂,h₃,h₄⟩,hn,h₅,h₆,h₇,h₈⟩:=h
 split at h₈<;>[skip;omega]
 rw[Line.aNY]
 refine⟨hn,?_,?_⟩
 · unfold Line.agE;omega
 unfold Line.agE
 omega
def Pass.aEe(x:Pass)(b c d h:ℕ):aB3:=
 if x.m06 b c d h then
  band (x.line b c d) (266-2*(b+c+d)) ((side 158).count 0 b c d) x.u.q (158-(x.u.ell+h))
 else ⟨0,0⟩
theorem m04{x:Pass}(hw:(x.aEe b c d h).Has a):
  x.m06 b c d h∧a<(side 158).count 0 b c d ∧
   x.u.q≤Line.agE (266-2*(b+c+d)) a ∧
   158≤a+(x.line b c d).aaK (Line.agE (266-2*(b+c+d)) a-x.u.q) 0+x.u.ell+h:=by
 unfold Pass.aEe at hw
 split at hw
 · obtain⟨hn,hs,hu⟩:=m05 hw
   exact⟨‹_›,hn,hs,by omega⟩
 · simp[aB3.Has] at hw
theorem m07(x:Pass)(b c d h:ℕ):
  (x.aEe b c d h).hi≤(side 158).count 0 b c d:=by
 unfold Pass.aEe
 split
 · exact min_le_left ..
 · exact Nat.zero_le _
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : ahI k} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Each byte specifies two previously certified local corrections.
The usable interval of each correction is recomputed from its support. -/
def m2B : List (List ℕ) := [
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a9615151529828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c9151525858579951515152581811595111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975913535d525c549159115151525c54915951515152585851595151515258585159515151525858515951515152585851595151515258181159511111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204444d420c53575254444d420c53575914444d424c58175914444d424c58175914444d424c58175914444d424c58175914444d424c58175918484d424818175911010102411111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020444470204040d020c04470204444d020c04474204444d020c044742444441020c04474904444102080807490444410208080749044441020808074904444102080807490c410102080807490101010201010109010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020444470204040d020c04470204040d020c04470203030d020c044102010101020c0441090101010208080109010101020808010901010102080801090101010208080109010101020101010901010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070208080d02030307020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020c04070207070702070707020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020c040702070707020,0x303000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30300000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30000000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030605030306050c01010504040a0904040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3000000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303000003030600030306050303060503030605030306050303060503030f050c03010904040102040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030f050c01010504040a090404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030f050c03010504040a0904040202040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3000000030306000303060503030605030306050303060503030f050c03010504040a0904040a020404020204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30300000303060003030605030306050303060503030f050c03010504040a0904040a0204040a02040402020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303060003030605030306050303060503030f050c03010504040a0904040a0204040a0204040a0204040202040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030600030306050303060503030f050c03010504040a0904040a0204040a0204040a0204040a020404020204040702040407020404070204040702040407020404070204040702040407020,0x30306050303060503030f050c03010504040a0904040a0204040a0204040a0204040a0204040a02040402020404070204040702040407020404070204040702040407020,0x303060503030f050c03010504040a0904040a0204040a0204040a0204040a0204040a0204040a0204040202040407020404070204040702040407020,0x3030f050c03010504040a0904040a0204040a0204040a0204040a0204040a0204040a0204040a020404020204040702040407020,0xc00000004040a0e04040a0204040a0204040a0204040a0204040a0204040a0204040a0204040a02040402020,0,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a961515152982821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c915152585857995151515258181159511111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975913535d525c549159115151525c5491595151515258585159515151525858515951515152585851595151515258585159515151525818115951111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204444d420c53575254444d420c53575914444d424c58175914444d424c58175914444d424c58175914444d424c58175914444d424c58175918484d42481817591101010241111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020444470204040d020c04470204444d020c04474204444d020c044742444441020c04474904444102080807490444410208080749044441020808074904444102080807490c41010208080749010101020101010901010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020444470204040d020c04470204040d020c04470203030d020c044102010101020c044109010101020808010901010102080801090101010208080109010101020808010901010102010101090101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070208080d0203030702010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020c0407020707070207070702020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30300000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30000000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030605030306050c01010504040a0904040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3000000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303000003030600030306050303060503030605030306050303060503030f050c0301090404010204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030f050c01010504040a09040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030f050c03010504040a090404020204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30306000303060503030605030306050303060503030f050c03010504040a0904040a02040402020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303060003030605030306050303060503030f050c03010504040a0904040a0204040a0204040202040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030605030306050303060503030f050c03010504040a0904040a0204040a0204040a020404020204040702040407020404070204040702040407020404070204040702040407020,0x30306050303060503030f050c03010504040a0904040a0204040a0204040a0204040a02040402020404070204040702040407020404070204040702040407020,0x303060503030f050c03010504040a0904040a0204040a0204040a0204040a0204040a0204040202040407020404070204040702040407020,0x3030f050c03010504040a0904040a0204040a0204040a0204040a0204040a0204040a020404020204040702040407020,0xc00000004040a0e04040a0204040a0204040a0204040a0204040a0204040a0204040a02040402020,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a96151515298282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c91515258585799515151525818115951111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975913535d525c549159115151525c549159515151525858515951515152585851595151515258585159515151525858515951515152581811595111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204444d420c53575254444d420c53575914444d424c58175914444d424c58175914444d424c58175914444d424c58175914444d424c58175918484d4248181759110101024111111911010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020444470204040d020c04470204444d020c04474204444d020c044742444441020c04474904444102080807490444410208080749044441020808074904444102080807490c4101020808074901010102010101090101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020444470204040d020c04470204040d020c04470203030d020c044102010101020c04410901010102080801090101010208080109010101020808010901010102080801090101010201010109010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070204040d020c03070208080d020707070202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020c040702070707020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30300000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x300000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30000000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030000030306000303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3000000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303000003030600030306050303060503030605030306050303060503030f050c030109040401020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030600030306050303060503030605030306050303060503030f050c01010504040a0904040702040407020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x30306000303060503030605030306050303060503030f050c03010504040a09040402020404070204040702040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x303060503030605030306050303060503030f050c03010504040a0904040a0204040202040407020404070204040702040407020404070204040702040407020404070204040702040407020,0x3030605030306050303060503030f050c03010504040a0904040a0204040a020404020204040702040407020404070204040702040407020404070204040702040407020,0x30306050303060503030f050c03010504040a0904040a0204040a0204040a02040402020404070204040702040407020404070204040702040407020,0x303060503030f050c03010504040a0904040a0204040a0204040a0204040a0204040202040407020404070204040702040407020,0x3030f050c03010504040a0904040a0204040a0204040a0204040a0204040a020404020204040702040407020,0xc00000004040a0e04040a0204040a0204040a0204040a0204040a0204040a02040402020,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a9615151529828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c9151525858579951515152581811595111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975913535d525c549159115151525c54915951515152585851595151515258585159515151525858515951515152585851595151515258181159511111125111111911010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204444d420c53575254444d420c53575914444d424c58175914444d424c58175914444d424c58175914444d424c58175914444d424c58175918484d424818175911010102411111191101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020444470204040d020c04470204444d020c04474204444d020c044742444441020c04474904444102080807490444410208080749044441020808074904444102080807490c410102080807490101010201010109010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020444470204040d020c04470204040d020c04470204040d020c044102010101020c0441020101010208080102010101020808010201010102080801020101010208080102010101020707070202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020c04070204040d020c04070204040d020c04070204040d020c04070204040d020c04070204040d020c04070204040d020c0407020c0d0d02070707020,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070204040a0b0404070204040a0b0404070204040a0b0404070204040a0b040407020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x300000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30300000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x300000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3030000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30000000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3030000030306000303060503030605030306050303060503030605030306050c01010504040a0904040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30306000303060503030605030306050303060503030605030306050c03010504040a0904040d0204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303060003030605030306050303060503030605030306050c030f050c0401090404010204040a0204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3030605030306050303060503030605030306050c030f050c01010504040a0e04040a0204040a0204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30306050303060503030605030306050c030f050c01010504040a0e04040a0e04040a0b04040a0b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303060503030605030306050c030f050c01010504040a0e04040a0e04040a0b04040a0b04040a0b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3030605030306050c030f050c01010504040a0e04040a0e04040a0b04040a0b04040a0b04040a0b04040a0b0404070b04040a0b0404070b0,0x30306050c030f050c01010504040a0e04040a0e04040a0b04040a0b04040a0b04040a0b04040a0b04040a0b0404070b0,0xc0f0f050c01010504040a0e04040a0e04040a0b04040a0b04040a0b04040a0b04040a0b04040b0b0,0xc00000004040a0e04040a0e04040a0b04040a0b04040a0b04040a0b04040b0b0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a961515152982821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c915152585857995151515258181159511111125111111911010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975913535d525c549159115151525c5491595151515258585159515151525858515951515152585851595151515258585159515151525818115951111112511111191101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204444d420c53575254444d420c53575914444d424c58175914444d424c58175914444d424c58175914444d424c58175914444d424c58175918484d42481817591101010241111119110101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020444470204040d020c04470204444d020c04474204444d020c044742444441020c04474244444102080807424444410208080742444441020808074244444102080807424c41010208080742410101020707070242020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d0204040702040407020444470204040d020c04470204040d020c04470204040d020c04470204040d020c04470204040d020c04470204040d020c04470204040d020c04470204040d020c0407020c0d0d02070707020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070204040a0b0404070204040a0b0404070204040a0b0404070204040a0b0404070204040a0b040407020,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3000000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x300000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30300000303060003030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x300000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d020404070204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3030000030306000303060503030605030306050303060503030605030306050c03010504040a0904040d0204040d020404070204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30306000303060503030605030306050303060503030605030306050c030f050c0401090404010204040a0204040a020404070204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303060003030605030306050303060503030605030306050c0306050c01010504040a0e04040a0204040a0204040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303060503030605030306050303060503030605060606050c01010504040a0504040a0e04040a0b04040a0b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x3030605030306050303060503030605060606050c0f0f0504040a0504040a0504040a0b04040a0b04040a0b04040a0b0404070b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x30306050303060503030605060606050c0f0f0504040a0504040a0504040a0b04040a0b04040a0b04040a0b04040a0b0404070b04040a0b0404070b04040a0b0404070b0,0x303060503030605060606050c0f0f0504040a0504040a0504040a0b04040a0b04040a0b04040a0b04040a0b04040a0b0404070b04040a0b0404070b0,0x3030605060606050c0f0f0504040a0504040a0504040a0504040a0b04040a0b04040a0b04040a0b04040a0b04040a0b0404070b0,0x60606050c0f0f0504040a0504040a0504040a0504040a0504040a0b04040a0b04040a0b04040a0b04040b0b0,0xc0f0f0504040a0504040a0504040a0504040a0504040a0504040a0b04040a0b04040b0b0,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a96151515298282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c91515258585799515151525818115951111112511111191101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975913535d525c549159115151525c549159515151525858515951515152585851595151515258585159515151525858515951515152581811595111111251111119110101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204444d420c53575254444d420c53575254444d424c58175254444d424c58175254444d424c58175254444d424c58175254444d424c58175258484d4248181752510101024717171252020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d0204040702040407020444470204040d020c04470204444d020c04474204444d024c04474244444d024c04474244444d024c04474244444d024c04474244444d024c04474244444d024c0447424c440d024c0747424c0d0d02470707024,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d0204040702040407020404070204040d020404070204040d020444474204040a024444474244040a0b0444474244040a0b0444474244040a0b0444474244040a0b0444474244040a0b0444474244040a0b0444474244040a0b040407424,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020404070204040d020404070204040d020404074204040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d020404070204040d020404074204040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x3000000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d020404070204040d020404074204040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x303000003030600030306050303060503030605030306050303060503030605030306050c01010504040a0904040d020404070204040d020404074204040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x300000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d0204040d020404074204040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x3030000030306000303060503030605030306050303060503030605030306050c034f050c040109040401020404074204040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x3030600030306050303060503030605030306050303060503030605034346050c01010504040a0e04040a024404074244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x30306000303060503030605030306050303060503030605034346050c03410504040a0944040a0244040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x303060503030605030306050303060503030605034346050c0f0f0504040a0944040a0244040a0b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x3030605030306050303060503030605034346050c0f0f0504040a0504040a0244040a0b04040a0b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x30306050303060503030605034346050c0f0f0504040a0504040a0504040a0b04040a0b04040a0b04040a0b0404074b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x303060503030605034346050c0f0f0504040a0504040a0504040a0504040a0b04040a0b04040a0b04040a0b0404074b04040a0b0404074b04040a0b0404074b0,0x3030605034346050c0f0f0504040a0504040a0504040a0504040a0504040a0b04040a0b04040a0b04040a0b0404074b04040a0b0404074b0,0x34346050c0f0f0504040a0504040a0504040a0504040a0504040a0504040a0b04040a0b04040a0b04040a0b0404074b0,0xc0f0f0504040a0504040a0504040a0504040a0504040a0504040a0504040a0b04040a0b04040b0b0,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a9615151529828216961111112511111191101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979914949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c9151525858579951515152581811595111111251111119110101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204444d420c54975254444d420c54975253535d525c549152515151525c54915951515152585851595151515258585159515151525858515951515152585851595151515258181159511111125717171252020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d0204040702040407020444470204040d020c04470204444d020c04474204545d525c53575254545d525c53575254545d525c53575254545d525c53575254545d525c53575254545d525c53575254545d525c53575258585d525c1757525c1d1d12571717125,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d02040407020404070204040d020404070204040d020444474204141d52545457525454575b145457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525c541752575757525,0x3030000030306000303060503030605030306050303060503030605030306050303060503030f050c030109040401020404070204040d020404070204040d020404074204141d52541417525454575b1454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d020404070204040d020404074204141d52541417525454575b1454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x303000003030600030306050303060503030605030306050303060503030605030306050c03010504040a0904040d0204040d020404074204141d52541417525454575b1454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x300000003030600030306050303060503030605030306050303060503030605030306050c034f050c040109040401020404074204141d52541417525454575b1454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x303000003030600030306050303060503030605030306050303060503030605034346050c01010504040a0e04141d52541417525454575b1454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x3030600030306050303060503030605030306050303060503030605034346050c03410504141a1954141d525454575b1454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x30306000303060503030605030306050303060503030605034346050c034f050c541a1954545a125454575b14545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x3030605030306050303060503030605030306050343460503434f050c54115514545a5954545752545457525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x30306050303060503030605030306050343460503434f050c53515514545a59545452525454575254545752545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x303060503030605030306050343460503434f050c53515514545a5954545a5254545252545457525454575254545752545457525454575254545752545457525454575254545752545457525,0x3030605030306050343460503434f050c53515514545a5954545a5254545a525454525254545752545457525454575254545752545457525454575254545752545457525,0x30306050343460503434f050c53515514545a5954545a5254545a5254545a52545452525454575254545752545457525454575254545752545457525,0x343460503434f050c53515514545a5954545a5254545a5254545a5254545a5254545252545457525454575254545752545457525,0x3434f050c53515514545a5954545a5254545a5254545a5254545a5254545a525454525254545752545457525,0xc50505054545a5e54545a5254545a5254545a5254545a5254545a5254545a52545452525,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979914949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a961515152982821696111111251111119110101020202020202020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204444d420c54975254848d420c54979254949d525c549792949491525c54979954949152585857995494915258585799549491525858579954949152585857995c915152585857995151515258181159511111125717171252020202020202020,0x300000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c030109040401020444470204040d020c04470204444d020484874204545d525c54975254545d525c54975254545d525c549152515151525c5491525151515258585152515151525858515251515152585851525151515258585152515151525c1757525c1d1d12571717125,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c01010504040a0904040d020404070204040d020444474204141d52545457525454575b1454575254545d525c54575254545d525c54575254545d525c54575254545d525c54575254545d525c54575254545d525c54575254545d525c5457525c5d5d52575757525,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c03010504040a0904040d0204040d020404074204141d52541417525454575b1454575b14545d525454575254545d525454575254545a525454575254545a5b5454575254545a5b5454575254545a5b5454575254545a5b5454575254545a5b545457525,0x303000003030600030306050303060503030605030306050303060503030605030306050c034f050c040109040401020404074204141d52541417525454575b1454575b14545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050c01010504040a0e04141d52541417525454575b1454575b14545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303000003030600030306050303060503030605030306050303060503030605034346050c03410504141a1954141d525454575b1454575b14545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x3030600030306050303060503030605030306050303060503030605034346050c034f050c541a1954545a125454575b14545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303060003030605030306050303060503030605030306050343460503434f050c54115514545a5954545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x30306050303060503030605030306050303060503434605034346450c53515554545a5954545d5254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303060503030605030306050303060503434605034346450c535f555c5451595454515254545a5254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x3030605030306050303060503434605034346450c535f555c51515554545a5e54545a5254545a5254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x30306050303060503434605034346450c535f555c51515554545a5e54545a5e54545a5b54545a5b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303060503434605034346450c535f555c51515554545a5e54545a5e54545a5b54545a5b54545a5b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x3434605034346450c535f555c51515554545a5e54545a5e54545a5b54545a5b54545a5b54545a5b54545a5b5454575b54545a5b5454575b5,0x34346450c535f555c51515554545a5e54545a5e54545a5b54545a5b54545a5b54545a5b54545a5b54545a5b5454575b5,0xc5f5f555c51515554545a5e54545a5e54545a5b54545a5b54545a5b54545a5b54545a5b54545b5b5,0xc50505054545a5e54545a5e54545a5b54545a5b54545a5b54545a5b54545b5b5,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503030f050c5351191484810904d4d79914949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605030306050c41010504848a4904444d420c54975254848d420c54979254949d925ca3a7a2a4949d925ca3a7a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a964949d929ca867a968989d92986867a96151515298282169611111125717171252020202020202020,0x30300000303060003030605030306050303060503030605030306050303060503030605030306050c0301050c044a090c044d0204444d020484874204545d525c54975254949d525c54979254949d525c549792949491525c54979294949152585857929494915258585792949491525858579294949152585857929c91515258585792915151525c1757529c1d1d12571717125,0x30000000303060003030605030306050303060503030605030306050303060503030605030306050c034f050c040109040401020444474204141d52545457525454575b1494975254545d525c54975254545d525c54975254545d525c54975254545d525c54975254545d525c54975254545d525c54975254545d525c54975254545d525c5457525c5d5d52575757525,0x30300000303060003030605030306050303060503030605030306050303060503030605034346050c01010504040a0e04141d52541417525454575b1454575b14545d525454575254545d525454575254545a525454575254545a5b5454575254545a5b5454575254545a5b5454575254545a5b5454575254545a5b5454575254545a5b545457525,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050c03410504141a1954141d525454575b1454575b14545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303000003030600030306050303060503030605030306050303060503030605034346050c034f050c541a1954545a125454575b14545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x30306000303060503030605030306050303060503030605030306050343460503434f050c54115514545a5954545d525454575254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x3030600030306050303060503030605030306050303060503434605034346450c53515554545a5954545d5254545d525454575254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x30306050303060503030605030306050303060503434605034346450c535f555c5451595454515254545a5254545a525454575254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303060503030605030306050303060503434605034346450c5356555c51515554545a5e54545a5254545a5254545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x303060503030605030306050343460503434645065656555c51515554545a5554545a5e54545a5b54545a5b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x3030605030306050343460503434645065656555c5f5f5554545a5554545a5554545a5b54545a5b54545a5b54545a5b5454575b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x30306050343460503434645065656555c5f5f5554545a5554545a5554545a5b54545a5b54545a5b54545a5b54545a5b5454575b54545a5b5454575b54545a5b5454575b5,0x343460503434645065656555c5f5f5554545a5554545a5554545a5b54545a5b54545a5b54545a5b54545a5b54545a5b5454575b54545a5b5454575b5,0x3434645065656555c5f5f5554545a5554545a5554545a5554545a5b54545a5b54545a5b54545a5b54545a5b54545a5b5454575b5,0x65656555c5f5f5554545a5554545a5554545a5554545a5554545a5b54545a5b54545a5b54545a5b54545b5b5,0xc5f5f5554545a5554545a5554545a5554545a5554545a5554545a5b54545a5b54545b5b5,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a82821696111111251111119110101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050303060503434f050c5351191484810904d4d79254949d925ca4e7a2a4949d925ca4e7a963a3ada2aca4e1a961a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162a8282169611111125717171252020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c41010504848a4e04545d525c54975254949d525c54979254949d925ca3a7a2a4949d925ca3a7a2a4949d929ca867a2a4949d929ca867a2a4949d929ca867a2a4949d929ca867a2a4949d929ca867a2a8989d92986867a2a15151529c276762ac1d1d12571717125,0x30300000303060003030605030306050303060503030605030306050303060503030605034346050c0341050c145a1954545d525454575b1494975254545d525c54975254949d525c54979254949d529c54979294949d529c54979294949d529c54979294949d529c54979294949d529c54979294949d529c5497929c945d529c5797929c5d5d52975757529,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050c034f050c541a1954545a125454575b14545d525454575254545d525494979254545a529494979294545a5b5494979294545a5b5494979294545a5b5494979294545a5b5494979294545a5b5494979294545a5b5494979294545a5b545457929,0x3030000030306000303060503030605030306050303060503030605030306050343460503434f050c54115514545a5954545d525454575254545d525454579254545a529454579294545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x303060003030605030306050303060503030605030306050303060503434605034346450c53515554545a5954545d5254545d525454579254545a529454579294545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x3030600030306050303060503030605030306050303060503434605034346450c539f555c545159545451525454579254545a529454579294545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x3030605030306050303060503030605030306050343460503434645039396555c51515554545a5e54545a529454579294545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x30306050303060503030605030306050343460503434645039396555c53915554545a5994545a5294545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x303060503030605030306050343460503434645039396555c5f5f5554545a5994545a5294545a5b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x3030605030306050343460503434645039396555c5f5f5554545a5554545a5294545a5b54545a5b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x30306050343460503434645039396555c5f5f5554545a5554545a5554545a5b54545a5b54545a5b54545a5b5454579b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x343460503434645039396555c5f5f5554545a5554545a5554545a5554545a5b54545a5b54545a5b54545a5b5454579b54545a5b5454579b54545a5b5454579b5,0x3434645039396555c5f5f5554545a5554545a5554545a5554545a5554545a5b54545a5b54545a5b54545a5b5454579b54545a5b5454579b5,0x39396555c5f5f5554545a5554545a5554545a5554545a5554545a5554545a5b54545a5b54545a5b54545a5b5454579b5,0xc5f5f5554545a5554545a5554545a5554545a5554545a5554545a5554545a5b54545a5b54545b5b5,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503030605034346050c9351151c94da995ca4eda2a4d4dd9254e4e7e964e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162a8282169611111125717171252020202020202020,0x303000003030600030306050303060503030605030306050303060503030605030306050343460503434f050c5351595494915254d4d79254949d925ca4e7a2a4949d925ca4e7a2a3a3ada2aca4e1a2a1a1a1a2aca4e1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a8a8a1a9a1a1a1a2a86861a9a1616162ac276762ac1d1d12571717125,0x300000003030600030306050303060503030605030306050303060503030605030306050343460503434f050c58115514949a5954545d525c54975254949d525c54979254a4ada2aca3a7a2a4a4ada2aca3a7a2a4a4ada2aca3a7a2a4a4ada2aca3a7a2a4a4ada2aca3a7a2a4a4ada2aca3a7a2a4a4ada2aca3a7a2a8a8ada2ac67a7a2ac6d6d62a7676762a,0x30300000303060003030605030306050303060503030605030306050303060503434605034346450c53515554545a5954545d5254545d525494979254646da2a4a4a7a2a4a4a7ab64a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2aca467a2a7a7a7a2a,0x303060003030605030306050303060503030605030306050303060503434605034346450c539f555c545159545451525454579254646da2a46467a2a4a4a7ab64a4a7ab64a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x303060003030605030306050303060503030605030306050343460503434645039396555c51515554545a5e54646da2a46467a2a4a4a7ab64a4a7ab64a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x3030605030306050303060503030605030306050343460503434645039396555c53915554646a69a4646da2a4a4a7ab64a4a7ab64a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x30306050303060503030605030306050343460503434645039396555c539f555ca46a69a4a4aa62a4a4a7ab64a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x3030605030306050303060503434605034346450393965553939f555ca461a564a4aaa9a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x30306050303060503434605034346450393965553939f555ca3a1a564a4aaa9a4a4a2a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x303060503434605034346450393965553939f555ca3a1a564a4aaa9a4a4aaa2a4a4a2a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x3434605034346450393965553939f555ca3a1a564a4aaa9a4a4aaa2a4a4aaa2a4a4a2a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x34346450393965553939f555ca3a1a564a4aaa9a4a4aaa2a4a4aaa2a4a4aaa2a4a4a2a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x393965553939f555ca3a1a564a4aaa9a4a4aaa2a4a4aaa2a4a4aaa2a4a4aaa2a4a4a2a2a4a4a7a2a4a4a7a2a4a4a7a2a4a4a7a2a,0x3939f555ca3a1a564a4aaa9a4a4aaa2a4a4aaa2a4a4aaa2a4a4aaa2a4a4aaa2a4a4a2a2a4a4a7a2a4a4a7a2a,0xca0a0a0a4a4aaaea4a4aaa2a4a4aaa2a4a4aaa2a4a4aaa2a4a4aaa2a4a4aaa2a4a4a2a2a,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050303060503434605039396555ce1616564e4eae964e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162a8282169611111125717171252020202020202020,0x3000000030306000303060503030605030306050303060503030605030306050303060503434605034346450c9351555c94da995ca4eda2a4d4dd9254e4e7e2a4e4eda2a4e4e7e2e4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a4e4e7e9a4e4e1a2a8a8a7e9ace1a1a2a8a8a7e9a1a1a1a2a86861a9a1616162ac276762ac1d1d12571717125,0x30300000303060003030605030306050303060503030605030306050303060503434605034346450c539f555c5391595494915254d4d79254a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e1a2a1a1a1a2aca4e1a2a1a1a1a2a8a8a1a2a1a1a1a2a8a8a1a2a1a1a1a2a8a8a1a2a1a1a1a2a8a8a1a2a1a1a1a2ac67a7a2ac6d6d62a7676762a,0x30306000303060503030605030306050303060503030605030306050343460503434645039396555c51515554949a5e54646da2a4a4a7a2a4a4a7ab64a4a7a2a4a4ada2aca4a7a2a4a4ada2aca4a7a2a4a4ada2aca4a7a2a4a4ada2aca4a7a2a4a4ada2aca4a7a2a4a4ada2aca4a7a2a4a4ada2aca4a7a2acadada2a7a7a7a2a,0x303060003030605030306050303060503030605030306050343460503434645039396555c53915554646a69a4646da2a4a4a7ab64a4a7ab64a4ada2a4a4a7a2a4a4ada2a4a4a7a2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a,0x3030605030306050303060503030605030306050343460503434645039396555c539f555ca46a69a4a4aa62a4a4a7ab64a4ada2a4a4a7a2a4a4ada2a4a4a7a2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x303060503030605030306050303060503434605034346450393965553939f555ca461a564a4aaa9a4a4ada2a4a4a7a2a4a4ada2a4a4a7a2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x30306050303060503030605034346050343464503939655539396955ca3a1a5a4a4aaa9a4a4ada2a4a4ada2a4a4a7a2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x303060503030605034346050343464503939655539396955ca3afa5aca4a1a9a4a4a1a2a4a4aaa2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x3030605034346050343464503939655539396955ca3afa5aca1a1a5a4a4aaaea4a4aaa2a4a4aaa2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x34346050343464503939655539396955ca3afa5aca1a1a5a4a4aaaea4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x343464503939655539396955ca3afa5aca1a1a5a4a4aaaea4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x3939655539396955ca3afa5aca1a1a5a4a4aaaea4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x39396955ca3afa5aca1a1a5a4a4aaaea4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba,0xcafafa5aca1a1a5a4a4aaaea4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4ababa,0xca0a0a0a4a4aaaea4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4ababa,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x30000000303060003030605030306050303060503030605030306050303060503030605034346050393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x3030000030306000303060503030605030306050303060503030605030306050343460503434645039396555ce1616564e4eae9a4e4ede2a4f4f7f2fce4e7e2a4f4f7f9bce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2e87871b9b1616162ac276762ac1d1d12571717125,0x30306000303060503030605030306050303060503030605030306050343460503434645039396555c9391555ca4eaa9aca4eda2a4e4eda2a4e4e7e2a4e4eda2a4e4e7e2e4e4e1a2a4e4e7e2e4e4e1a2a4e4e7e2e4e4e1a2a4e4e7e2e4e4e1a2a4e4e7e2e4e4e1a2a8a8a7e2ece1a1a2a8a8a7e2e1a1a1a2ac67a7a2ec6d6d62a7676762a,0x303060003030605030306050303060503030605030306050343460503434645039396555c539f555ca3aa69a4a4aa62a4e4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4e7a2a4a4ada2aca4a7a2acadada2a7a7a7a2a,0x30306050303060503030605030306050303060503434605034346450393965553939f555ca461a564a4aaa9a4a4ada2a4a4a7a2a4a4ada2a4a4a7a2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a4a4aaaba4a4a7a2a,0x3030605030306050303060503030605034346050343464503939655539396955ca3a1a5a4a4aaa9a4a4ada2a4a4ada2a4a4a7a2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x30306050303060503030605034346050343464503939655539396955ca3afa5aca4a1a9a4a4a1a2a4a4aaa2a4a4aaa2a4a4a7a2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x303060503030605034346050343464503939655539396955ca3a6a5aca1a1a5a4a4aaaea4a4aaa2a4a4aaa2a4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x30306050343460503434645039396555393969556a6a6a5aca1a1a5a4a4aaa5a4a4aaaea4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x343460503434645039396555393969556a6a6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x3434645039396555393969556a6a6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x39396555393969556a6a6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba4a4aaaba4a4a7aba,0x393969556a6a6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7aba,0x6a6a6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4ababa,0xcafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4ababa,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x300000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x303000003030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x303060003030605030306050303060503030605030306050303060503434605034346450393965553a3afa5acf3f1b9bce4e1a9a4f4fdf9bcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x3030600030306050303060503030605030306050303060503434605034346450393965553939f555ce861a564e4eae9a4e4ede2a4f4f7f2fce4e7e2a4f4f7f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2e4f4f2f2fce4e7e2ecf8b2f2f7e7e7e2e8b8b2f2f1a1a1a2ec77b7b2fc6d6d62a7676762a,0x303060503030605030306050303060503030605034346050343464503939655539396955ca3a1a5aca4eaa9aca4eda2a4e4eda2a4e4e7e2a4e4eda2e4e4e7e2e4e4eda2e4e4e7e2e4e4eda2e4e4e7e2e4e4eda2e4e4e7e2e4e4eda2e4e4e7e2e4e4eda2eca4e7e2ece4ada2eca7e7e2ecadada2e7a7a7a2e,0x3030605030306050303060503030605034346050343464503939655539396955ca3efa5aca4a1a9a4a4a1a2a4e4e7e2a4a4aaa2e4e4e7e2e4a4aaaba4e4e7e2e4a4aaaba4e4e7e2e4a4aaaba4e4e7e2e4a4aaaba4e4e7e2e4a4aaaba4e4e7e2e4a4aaaba4e4e7e2e4a4aaaba4a4a7e2e,0x303060503030605030306050343460503434645039396555393969553e3e6a5aca1a1a5a4a4aaaea4a4aaa2e4a4a7e2e4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x3030605030306050343460503434645039396555393969553e3e6a5aca3e1a5a4a4aaa9e4a4aaa2e4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x30306050343460503434645039396555393969553e3e6a5acafafa5a4a4aaa9e4a4aaa2e4a4aaaba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x343460503434645039396555393969553e3e6a5acafafa5a4a4aaa5a4a4aaa2e4a4aaaba4a4aaaba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x3434645039396555393969553e3e6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x39396555393969553e3e6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7eba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x393969553e3e6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7eba4a4aaaba4a4a7eba,0x3e3e6a5acafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4aaaba4a4aaaba4a4a7eba,0xcafafa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaa5a4a4aaaba4a4aaaba4a4ababa,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090101010901010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x3000000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x3030000030306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x3030600030306050303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x3030600030306050303060503030605030306050303060503434605034346450393965553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x3030605030306050303060503030605030306050343460503434645039396555393969553e3efa5acf3f1b9bce4e1a9a4f4fdf2fcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x30306050303060503030605030306050343460503434645039396555393969553e3e6a5ace1a1a5a4e4eaeea4f4fdf2f4f4f7f2fcf4f7f2f4f4f7f2fcf4f7f2f4f4f2f2fcf4f7f2f4f4f2f2fcf4f7f2f4f4f2f2fcf4f7f2f4f4f2f2fcf4f7f2fcf2f2f2f7f7f7f2fcb2f2f2fcbdbdb2f7b7b7b2f,0x303060503030605030306050343460503434645039396555393969553e3e6a5aca3e1a5acb4fab9f4f4fdf2f4f4f7fbb4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2fcf4b7f2f7f7f7f2f,0x3030605030306050343460503434645039396555393969553e3e6a5aca3efa5acf4bab9f4f4fab2f4f4f7fbb4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x30306050343460503434645039396555393969553e3e6a5a3e3efa5acf4b1f5b4f4faf9f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x343460503434645039396555393969553e3e6a5a3e3efa5acf3f1f5b4f4faf9f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3434645039396555393969553e3e6a5a3e3efa5acf3f1f5b4f4faf9f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x39396555393969553e3e6a5a3e3efa5acf3f1f5b4f4faf9f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x393969553e3e6a5a3e3efa5acf3f1f5b4f4faf9f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3e3e6a5a3e3efa5acf3f1f5b4f4faf9f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3e3efa5acf3f1f5b4f4faf9f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f,0xcf0f0f0f4f4fafef4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f,0,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x30000000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x30300000303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x30306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x30306000303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x30306050303060503030605030306050303060503434605034346450393965553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x30306050303060503030605030306050343460503434645039396555393969553e3e6a5acf3f1b5bcf3f1b9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x303060503030605030306050343460503434645039396555393969553e3e6a5a3e3efa5acf3f1f9fcf4f1f2f4f4fdf2fcf3f7f2f3f3fdf2fcf1f1f2f3f3fdf2fcf1f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f8f8f1f9f3f3fdf2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x3030605030306050343460503434645039396555393969553e3e6a5a3e3efa5acf8b1f5b4f4faf9f4f4fdf2f4f4f7f2fcf4f7f2f4f4f7f2fcf4f7f2f4f4f2f2fcf4f7f2f4f4f2f2fcf4f7f2f4f4f2f2fcf4f7f2f4f4f2f2fcf4f7f2fcf2f2f2f7f7f7f2f2f2f2f2f,0x30306050343460503434645039396555393969553e3e6a5a3e3e6e5acf3f1f5f4f4faf9f4f4fdf2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x343460503434645039396555393969553e3e6a5a3e3e6e5a3f3fff5fcf3f1f9f4f4f1f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3434645039396555393969553e3e6a5a3e3e6e5a3f3fff5fcf1f1f5f4f4faf9f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x39396555393969553e3e6a5a3e3e6e5a3f3fff5fcf3f1f5f4f4faf9f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x393969553e3e6a5a3e3e6e5a3f3fff5fcf3f1f5f4f4faf9f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3e3e6a5a3e3e6e5a3f3fff5fcf3f1f5f4f4faf9f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3e3e6e5a3f3fff5fcf3f1f5f4f4faf9f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f4f4f7f2f4f4f7f2f,0x3f3fff5fcf3f1f5f4f4faf9f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f4f4f7f2f4f4f7f2f,0xcf0f0f0f4f4fafef4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4faf2f4f4f2f2f,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x300000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020101010201010102010101020101010201010102010101020202020202020202020202020,0x303000003030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x303060003030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x303060503030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x303060503030605030306050303060503434605034346450393965553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x303060503030605030306050343460503434645039396555393969553e3e6a5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x3030605030306050343460503434645039396555393969553e3e6a5a3e3e6e5acf3f1f5fcf3f1f9f3f3f1f2fcf1f1f2f3f3fdf2fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x30306050343460503434645039396555393969553e3e6a5a3e3e6e5a3f3fff5fcf3f1f9fcf4f1f2f4f4fdf2fcf4f7f2f4f4fdf2fcf1f1f2f4f4fdf2fcf1f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x343460503434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf1f1f5f4f4faf9f4f4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2f,0x3434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf3f1f5f4f4faf9f4f4fdf2f4f4fdf2f4f4f7f2f4f4faf2f4f4f7f2f4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x39396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf3fff5fcf4f1f9f4f4f1f2f4f4faf2f4f4faf2f4f4f7f2f4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x393969553e3e6a5a3e3e6e5a3f3f6f5fcf3fff5fcf1f1f5f4f4fafef4f4faf2f4f4faf2f4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6a5a3e3e6e5a3f3f6f5fcf3fff5fcf1f1f5f4f4fafef4f4fafef4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6e5a3f3f6f5fcf3fff5fcf1f1f5f4f4fafef4f4fafef4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3f3f6f5fcf3fff5fcf1f1f5f4f4fafef4f4fafef4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf,0xcfffff5fcf1f1f5f4f4fafef4f4fafef4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcf0f0f0f4f4fafef4f4fafef4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0,0,0],
[0x3030000030306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090101010901010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x3030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125111111911010102010101020101010201010102010101020202020202020202020202020,0x3030600030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x3030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x3030605030306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x3030605030306050303060503434605034346450393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x3030605030306050343460503434645039396555393969553e3e6a5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x30306050343460503434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5f1f1f1f5f3f3f1f9fcf1f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x343460503434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf3f1f5fcf1f1f9fcf1f1f2fcf1f1f2f4f4fdf2fcf1f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x3434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf3fff5fcf4f1f9fcf4f1f2f4f4faf2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2f,0x39396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf3f6f5fcf1f1f5f4f4fafef4f4faf2f4f4faf2f4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x393969553e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcf1f1f5f4f4faf5f4f4fafef4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf,0x6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0],
[0x30306000303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195111111911010109010101090101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x30306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a828216961111112511111191101010201010102010101020202020202020202020202020,0x30306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x30306050303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125717171252020202020202020,0x30306050303060503434605034346450393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x30306050343460503434645039396555393969553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x343460503434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5f3f3fff5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x3434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5fcf3f6f5f1f1f1f5fcf1f1fefcf1f1f2f8f8f1f2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x39396555393969553e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcf1f1f5fcf1f1f5fcf4fafefcf4f1f2f4f4faf2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2f,0x393969553e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf,0x6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0,0],
[0x303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a828216961111119511111191101010901010109010101090e0e0e0e0e0e0e0e0e0e0e0e0,0x303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a82821696111111251111119110101020202020202020202020202020,0x303060503030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125c12525252020202020202020,0x303060503434605034346450393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac276762ac1d1d12571717125,0x343460503434645039396555393969553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x3434645039396555393969553e3e6a5a3e3e6e5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x39396555393969553e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fffffff5f8f8f1f5f8f8f1f5f8f8f1fef8f8f1f2f8f8f1f2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x393969553e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f8f8fff5fcf8f1f5fcf8f1f5fcf4fafefcf4f1f2f4f4faf2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2f,0x3e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf,0x6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0,0],
[0x3030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a82821696111111951111119110101090e0e0e0e0e0e0e0e0e0e0e0e0,0x3030605034346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a8282169611111125252525252020202020202020,0x3434605034346450393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162ac22a2a2ac125252525252525,0x3434645039396555393969553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc77b7b2fc6d6d62a7676762a,0x39396555393969553e3e6a5a3e3e6e5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x393969553e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fffffff5f8f8fff5f8f8fff5f8f8f1f5f8f8f1f5f8f8f1fef8f8f1f2f8f8f1f2f8f8f1f2f4f4fdf2f8f8f1f2f4f4fdf2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x3e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f8f8fff5f8f8fff5f8f8fff5fcf8f1f5fcf8f1f5fcf4fafefcf4f1f2f4f4faf2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2f,0x3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf4f4fafbf4f4f7fbf,0x3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf,0x6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0,0,0],
[0x34346050393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169a8282169611111195e5e5e5e5e0e0e0e0e0e0e0e0,0x34346450393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f87871b9b1616162a2a2a2a2a2525252525252525,0x39396555393969553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9f8b8b1f2f1b1b1b2fc72f2f2fc62a2a2a2a2a2a2a,0x393969553e3e6a5a3e3e6e5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcbdbdb2f7b7b7b2f,0x3e3e6a5a3e3e6e5a3f3f6f5f6f6f6f5fffffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8f1f5f8f8f1f5f8f8f1fef8f8f1f2f8f8f1f2f8f8f1f2f4f4fdf2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x3e3e6e5a3f3f6f5f6f6f6f5fcfffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5fcf8f1f5fcf8f1f5fcf4fafefcf4f1f2f4f4faf2fcf4fdf2f4f4f7f2fcf4fdf2f4f4f7f2f,0x3f3f6f5f6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4f7fbf,0x6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0,0,0],
[0x393965553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9f87871b9b1616169aeaeaeaeae5e5e5e5e5e5e5e5,0x393969553e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f8b8b1f2f1b1b1b2f2f2f2f2f2a2a2a2a2a2a2a2a,0x3e3e6a5a3e3e6e5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f8f8f1f9f1f1f1f2f1f1f1f9fcb2f2f2fcb2f2f2f2f2f2f2f,0x3e3e6e5a3f3f6f5f6f6f6f5fffffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8f1f5f8f8f1f5f8f8f1fef8f8f1f2f8f8f1f2f8f8f1f2fcfdfdf2f7f7f7f2f2f2f2f2f,0x3f3f6f5f6f6f6f5fcfffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5fcf8f1f5fcf8f1f5fcf4fafefcf4f1f2f4f4faf2fcf4fdf2f4f4f7f2f,0x6f6f6f5fcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fafbf4f4fafbf4f4fbfbf,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0,0,0,0],
[0x3e3e6a5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9f8b8b1f9f1b1b1b9fefefefefeaeaeaeaeaeaeaea,0x3e3e6e5a3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f8f8f1f9f1f1f1f9f1f1f1f9f2f2f2f2f2f2f2f2f2f2f2f2f,0x3f3f6f5f6f6f6f5fffffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8f1f5f8f8f1f5f8f8f1fef8f8f1f2fcf2f2f2fcf2f2f2f2f2f2f2f,0x6f6f6f5fcfffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5fcf8f1f5fcf8f1f5fcfafafefcfafaf2f2f2f2f2f,0xcfffff5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4faf5f4f4fafbf4f4fafbf4f4fbfbf,0,0,0,0,0,0],
[0x3f3f6f5f3f3f6f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f8f8f1f5f1f1f1f9f1f1f1f9fefefefefefefefefefefefef,0x6f6f6f5fffffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8f1f5f8f8f1f5fefefefef2f2f2f2f2f2f2f2f,0xcfffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5fcfefefefcfefefefefefefef,0,0,0,0,0,0,0],
[0xffffff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5f8f8fff5fefefefefefefefefefefefef,0,0,0,0,0,0,0]]
def m2E (b c d h : ℕ) :=
  ((((m2B[d]?.getD [])[c]?.getD 0) >>> (32*b+8*h)) % 256)
def m2C (b c d h : ℕ) := m2A (m2E b c d h % 4)
def m2D (b c d h : ℕ) := m2A (m2E b c d h / 4)
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def m4B(b c d h:ℕ):=(m2C b c d h).aEe b c d h
def m4C(b c d h:ℕ):=(m2D b c d h).aEe b c d h
def ahw(u:aB3)(n:ℕ):=if u.lo<u.hi then u.lo else n
def aKV(b c d h:ℕ):=
 let u:=m4B b c d h
 let v:=m4C b c d h
 let n:=(side 158).count 0 b c d
 n-(u.hi-u.lo+(min v.hi (ahw u n)-v.lo))
def m2s(b c d:ℕ):=loop (aKV b c d) 4
def m4n(b c d h:ℕ):=
 let u:=m4B b c d h
 let v:=m4C b c d h
 let n:=(side 158).count 0 b c d
 Ico u.lo u.hi ∪ Ico v.lo (min v.hi (ahw u n))
def m4t(x:Shape):=
 (range 4).filter fun h=>x 0∉m4n (x 1) (x 2) (x 3) h
theorem m4o{a b c d h:ℕ}(ha:a∈m4n b c d h):
  ∃x:Pass,x.Ok∧(x.aEe b c d h).Has a:=by
 simp only[m4n,mem_union,mem_Ico,lt_min_iff] at ha
 rcases ha with h₀|h₁
 · exact⟨m2C b c d h,ger _,h₀⟩
 exact⟨m2D b c d h,ger _,h₁.1,h₁.2.1⟩
theorem m4A(b c d h:ℕ):aKV b c d h =
  ∑a∈range ((side 158).count 0 b c d),if a∉m4n b c d h then 1 else 0:=by
 let n:=(side 158).count 0 b c d
 let u:=m4B b c d h
 let v:=m4C b c d h
 let l:=min v.hi (ahw u n)
 have hu:u.hi≤n:=m07 ..
 have hv:v.hi≤n:=m07 ..
 have hl:l≤n:=(min_le_left ..).trans hv
 have hs:m4n b c d h⊆range n:=by
  intro a ha
  obtain⟨x,_,hx⟩:=m4o ha
  exact mem_range.mpr (m04 hx).2.1
 have hd:Disjoint (Ico u.lo u.hi) (Ico v.lo l):=by
  apply disjoint_left.mpr
  intro a ha he
  rw[mem_Ico] at ha he
  unfold l ahw at he
  split at he<;>omega
 have he:(range n).filter (fun a=>a∉m4n b c d h) =
   range n \ m4n b c d h:=by ext;simp
 rw[←sum_filter,sum_const,smul_eq_mul,mul_one,he,card_sdiff_of_subset hs,
  card_range,show m4n b c d h=Ico u.lo u.hi ∪ Ico v.lo l from rfl,
  card_union_of_disjoint hd,Nat.card_Ico,Nat.card_Ico]
 rfl
theorem m4D(b c d:ℕ):
  m2s b c d= ∑a∈range ((side 158).count 0 b c d),(m4t (vec a b c d)).card:=by
 rw[m2s,loop_eq]
 simp only[m4A]
 rw[sum_comm]
 refine sum_congr rfl fun a _=> ?_
 rw[←sum_filter,sum_const,smul_eq_mul,mul_one]
 rfl
def m2u:= ∑x∈(side 158).tiles 0,(m4t x).card
theorem m2t:
  rows 90 25 ((side 158).clipped 0 m2s)=m2u:=
 (side 158).form 0 _ _ (fun b c d _=>m4D b c d)
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{V:Submodule k (Mix.Stream k)}
def Closed(α:k)(V:Submodule k (Mix.Stream k)):=
 ∀{n g e p r:ℕ} {x:Mix.Stream k},n≤213→n+g≤268→m0X base p r →
  Pack α n g 95 e p r 1 x→x∈V
def m0Z(α:k)(V:Submodule k (Mix.Stream k)):=
 ∀x:Mix.Stream k,(∀y:ahI k,aGg α^158∣x (aGg α^5*y))→x∈V
theorem m02{x:Pass}(hx:x.Ok)
  (hw:(x.aEe b c d h).Has a)
  (killed:m0Z α V)(closed:Closed α V)
  (ht:(side 158).Ok 0 a b c d)
  (hLi:∀h' a' b' c' d',(side 158).Ok 0 a' b' c' d' →
   b+2*c+3*d≤b'+2*c'+3*d' →
   (b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   atom α 1 h' a' b' c' d'∈V):
  atom α 1 h a b c d∈V:=by
 obtain⟨hcat,hwF,hFG,hwG,hGG⟩:=hx
 obtain⟨hbox,_,hr,hu⟩:=m04 hw
 obtain⟨hi,hj,hk,hz,htw,htl,htp,htr⟩:=hbox
 obtain⟨hn,hb,hL,hc⟩:=(m03 158).mp ht
 clear hw ht hb hc
 let T:=Line.agE (266-2*(b+c+d)) a
 let o:=a-T
 let step:=h-(4-x.u.z)
 let a₀:=T-x.u.q
 let b₀:=b-x.u.i
 let c₀:=c-x.u.j
 let d₀:=d-x.u.k
 have hT:T≤a∧a+T+2*(b+c+d)≤266:=by clear * - hL;unfold T Line.agE;omega
 have ha:x.u.q+o+a₀=a:=by change x.u.q≤T at hr;clear * - hT hr;unfold o a₀;omega
 have hb':x.u.i+b₀=b:=Nat.add_sub_of_le hi
 have hc':x.u.j+c₀=c:=Nat.add_sub_of_le hj
 have hd':x.u.k+d₀=d:=Nat.add_sub_of_le hk
 have hh:4-x.u.z+step=h:=Nat.add_sub_of_le hz
 let γ:=(x.line b c d).aaK a₀ 0
 have hγ:γ=asd.aQA.m0h a₀ b₀ c₀ (x.w-(b₀+2*c₀+3*d₀))
   (x.l-d₀) (x.p-(c₀+d₀)) (x.r-(c₀+2*d₀)):=by rfl
 have he:158≤x.u.order+o+(a₀+γ+step):=by
  change 158≤a+γ+x.u.ell+h at hu
  clear * - hu hh ha
  unfold Rule.order
  omega
 rw[←hh,←ha,←hb',←hc',←hd']
 refine advance (m00 α hcat) htw htl htp htr hγ he killed ?_ ?_
 · intro y hy
   have h₁:x.u.degree+o+(a₀+b₀+c₀+d₀)≤213:=by clear * - hn ha hb' hc' hd';unfold Rule.degree;omega
   have h₂:x.u.degree+o+(a₀+b₀+c₀+d₀)+(x.u.degree+(a₀+b₀+c₀+d₀))≤268:=by
    clear * - hT ha hb' hc' hd'
    unfold Rule.degree;unfold o at *;omega
   exact closed h₁ h₂ hFG (hy.mono le_rfl le_rfl ((Nat.add_comm ..).le.trans hwF) le_rfl (by clear * -;omega) (by clear * -;omega) le_rfl)
 intro h' a' b' c' d' ha' ho hu' hcmp hw' hcp hr'
 clear killed closed hcat hFG hwF hr hu hi hj hk hz htw htl htp htr hγ he hh
 refine hLi _ _ _ _ _ ((m03 158).mpr ?_) (by omega) (by omega)
 refine⟨by omega,by omega,?_,m01 hGG (by omega) (by omega)⟩
 clear * - hT ha hb' hc' hd' ha' ho
 unfold o at *
 omega
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def cells(T:m0Y)(f:Shape→ℕ):=
 (T.tiles 0).sigma fun x=>range (f x)
def m4v:=((side 158).tiles 0).sigma m4t
abbrev m4g:= ↥(cells base (base.charge 0))
abbrev m4i:= ↥m4v
abbrev m4h:= ↥(cells (side 148) ((side 148).charge 0))
abbrev m32:=m4g ⊕ m4i ⊕ m4h
theorem m2z:Fintype.card m32=base.aav 0+(m2u+(side 148).aav 0):=by
 have hb:Fintype.card m4g=base.aav 0:=by
  simp[m4g,cells,card_sigma,m0Y.aav]
 have hh:Fintype.card m4h=(side 148).aav 0:=by
  simp[m4h,cells,card_sigma,m0Y.aav]
 have hl:Fintype.card m4i=m2u:=by
  simp[m4i,m4v,card_sigma,m2u]
 rw[Fintype.card_sum,Fintype.card_sum,hb,hh,hl]
def m4b(α:k):ahI k →ₗ[k] m0Y.Output α 158:=
 LinearMap.pi fun y=>(project α 158).comp (LinearMap.mulLeft k (xx 3+aGg α^6*y))
def m4r(α:k):ahI k →ₗ[k] m0Y.Output α 158:=
 LinearMap.pi fun y=>(project α 158).comp (LinearMap.mulLeft k (aGg α^10*y))
def m4q(α:k)(j:Σ _:Shape,ℕ):=
 (aHr α).raw j.2 (j.1 0) (j.1 1) (j.1 2) (j.1 3)
def column(α:k):m32→m0Y.Output α 158:=
 Sum.elim (fun j=>bhv α 158 0 (m4q α j.val))
  (Sum.elim (fun j=>m4b α (m4q α j.val)) (fun j=>m4r α (m4q α j.val)))
def m4d(α:k):Submodule k (m0Y.Output α 158):=
 Submodule.span k (Set.range (column α))
instance m4p:Module.Finite k (m4d α):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem m35(α:k):finrank k (m4d α)≤Fintype.card m32:=by
 rw[m4d]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem m4m(α:k)(h:ℕ)(ht:base.Ok 0 a b c d):
  bhv α 158 0 ((aHr α).raw h a b c d)∈m4d α:=by
 refine m2g (T:=base) rfl ?_ ?_ ht
 · intro x hx
   ext1 y
   change project α 158 ((bm1 α y)^0*x)=0
   rw[pow_zero,one_mul]
   exact aGV.mpr hx
 intro j a b c d ht hj
 have hc:(⟨vec a b c d,j⟩:Σ _:Shape,ℕ)∈cells base (base.charge 0):=
  mem_sigma.mpr ⟨afH.mpr ht,mem_range.mpr hj⟩
 exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl ⟨_,hc⟩,rfl⟩)
theorem m4s(α:k)(h:ℕ)(ht:(side 148).Ok 0 a b c d):
  m4r α ((aHr α).raw h a b c d)∈m4d α:=by
 refine m2g (T:=side 148) rfl ?_ ?_ ht
 · intro x hx
   ext1 y
   change project α 158 ((aGg α^10*y)*x)=0
   rw[aGV,show 158=10+148 by decide,pow_add]
   exact mul_dvd_mul (dvd_mul_right _ _) hx
 intro j a b c d ht hj
 have hc:(⟨vec a b c d,j⟩:Σ _:Shape,ℕ)∈cells (side 148) ((side 148).charge 0):=
  mem_sigma.mpr ⟨afH.mpr ht,mem_range.mpr hj⟩
 exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr (Sum.inr ⟨_,hc⟩),rfl⟩)
theorem m4w(hc:(side 158).bhC 0 c d≠[])
  (hp:a+b≤c+d+1)(hr:a+2*b≤c+2*d+2):base.bhC 0 a b≠[]:=by
 obtain⟨x,hx⟩:=List.exists_mem_of_ne_nil _ hc
 obtain⟨hs,h₁,h₂⟩:=m2d.mp hx
 simp only[side,m2j,show ¬(90:ℕ)=95 by decide,if_false,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact m01 (p:=43) (r:=47) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
 · exact m01 (p:=41) (r:=49) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
 · exact m01 (p:=39) (r:=51) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
 · exact m01 (p:=37) (r:=56) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
theorem m4j(α:k)(h:ℕ)(ht:(side 158).Ok 0 a b c d):
  bhv α 158 0 (aGg α^4*xx 3*(aHr α).raw h a b c d)∈m4d α:=by
 obtain⟨hd,hw,hL,hs⟩:=(m03 _).mp ht
 have hv:
   aGg α^4*xx 3*(aHr α).raw h a b c d =
   (aHr α).raw h (a+1) b c d -
   (aHr α).raw (h+1) a (b+1) c d +
   (aHr α).raw (h+2) a b (c+1) d -
   (aHr α).raw (h+3) a b c (d+1):=by
  simp only[aHr,Jet.raw,pow_add,pow_one]
  rw[show aGg α^4*xx 3=aGe α-aGg α*xx 0-aGg α^2*xx 1 -
     aGg α^3*xx 2 by unfold aGe;ring]
  ring
 rw[hv,map_sub,map_add,map_sub]
 exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
  (m4m _ _ (m2k.mpr ⟨by omega,by omega,by omega,m4w hs (by omega) (by omega)⟩))
  (m4m _ _ (m2k.mpr ⟨by omega,by omega,by omega,m4w hs (by omega) (by omega)⟩)))
  (m4m _ _ (m2k.mpr ⟨by omega,by omega,by omega,m4w hs (by omega) (by omega)⟩)))
  (m4m _ _ (m2k.mpr ⟨by omega,by omega,by omega,m4w hs (by omega) (by omega)⟩))
theorem m4z(α:k)(arg:ahI k):
  m4b α (aGg α^4*arg)=bhv α 158 0 (aGg α^4*xx 3*arg)+m4r α arg:=by
 ext1 y
 change project α 158 ((xx 3+aGg α^6*y)*(aGg α^4*arg)) =
  project α 158 (bm1 α y^0*(aGg α^4*xx 3*arg))+project α 158 ((aGg α^10*y)*arg)
 rw[←map_add,pow_zero,one_mul]
 apply congrArg (project α 158)
 ring
theorem m4k(α:k)(h:ℕ)(ht:(side 158).Ok 0 a b c d):
  m4b α ((aHr α).raw (h+4) a b c d)∈m4d α:=by
 have ok:(side 148).Ok 0 a b c d:=(m03 148).mpr ((m03 _).mp ht)
 have hl:(aHr α).raw (h+4) a b c d=aGg α^4*(aHr α).raw h a b c d:=by
  simp only[aHr,Jet.raw,pow_add]
  ring
 rw[hl,m4z]
 exact Submodule.add_mem _ (m4j α h ht) (m4s α h ok)
def compress(α:k):Mix.Stream k →ₗ[k] m0Y.Output α 158:=
 LinearMap.pi fun y=>(project α 158).comp (LinearMap.proj (aGg α^5*y))
def d3a(α:k):=(m4d α).comap (compress α)
theorem m4l(α:k)(h a b c d:ℕ):
  atom α 1 h a b c d∈d3a α↔m4b α ((aHr α).raw h a b c d)∈m4d α:=by
 change compress α (atom α 1 h a b c d)∈m4d α↔_
 have he:compress α (atom α 1 h a b c d)=m4b α ((aHr α).raw h a b c d):=by
  ext1 y
  change project α 158 (bm1 α (aGg α^5*y)^1*_)=project α 158 ((xx 3+aGg α^6*y)*_)
  rw[pow_one,bm1,←mul_assoc,←pow_succ']
 rw[he]
theorem m4y(α:k):m0Z α (d3a α):=by
 intro x hx
 change compress α x∈m4d α
 have he:compress α x=0:=by
  ext1 y
  exact aGV.mpr (hx y)
 rw[he]
 exact Submodule.zero_mem _
theorem m4x(α:k):Closed α (d3a α):=by
 intro n g e p r x hn hg hs hx
 induction hx with
 | zero=>exact Submodule.zero_mem _
 | add _ _ h₁ h₂=>exact Submodule.add_mem _ h₁ h₂
 | sub _ _ h₁ h₂=>exact Submodule.sub_mem _ h₁ h₂
 | base i h a b c d ht hu hv _ hp hr hi=>
  have hi0:i=0:=by omega
  subst i
  have hc:=m01 (c:=c) (d:=d) hs (by omega) (by omega)
  have hq:base.Ok 0 a b c d:=m2k.mpr ⟨by omega,by omega,by omega,hc⟩
  change compress α (atom α 0 h a b c d)∈m4d α
  have he:compress α (atom α 0 h a b c d) =
    bhv α 158 0 ((aHr α).raw h a b c d):=by
   ext1 y
   change project α 158 (bm1 α _^0*_)=project α 158 (bm1 α _^0*_)
   rw[pow_zero,pow_zero]
  rw[he]
  exact m4m α h hq
theorem m4u(α:k)(h:ℕ)(ht:(side 158).Ok 0 a b c d):
  m4b α ((aHr α).raw h a b c d)∈m4d α:=by
 rw[←m4l]
 suffices ∀u v h a b c d,(side 158).Ok 0 a b c d →
   90-(b+2*c+3*d)<u→50-(c+2*d)<v→atom α 1 h a b c d∈d3a α from
  this 91 51 _ _ _ _ _ ht (by omega) (by omega)
 clear ht h
 intro u
 induction u with
 | zero=>intros;omega
 | succ u hu=>
  intro v
  induction v with
  | zero=>intros;omega
  | succ v hv=>
   intro h a b c d ht he hf
   by_cases h4:h<4
   · by_cases hi:a∈m4n b c d h
     · obtain⟨x,hx,hb⟩:=m4o hi
       refine m02 hx hb (m4y α) (m4x α) ht ?_
       intro h' a' b' c' d' ht' hw hr
       have hw':b'+2*c'+3*d'≤90:=((m03 158).mp ht').2.1
       have hr':c'+2*d'≤50:=by have hh:2*0+c'+2*d'≤50:=ht'.2.2.2.2.2.1;omega
       by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
       · exact hv _ _ _ _ _ ht' (by omega) (by omega)
       exact hu 51 _ _ _ _ _ ht' (by omega) (by omega)
     rw[m4l]
     have hc:(⟨vec a b c d,h⟩:Σ _:Shape,ℕ)∈m4v:=
      mem_sigma.mpr ⟨afH.mpr ht,mem_filter.mpr ⟨mem_range.mpr h4,hi⟩⟩
     exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr (Sum.inl ⟨_,hc⟩),rfl⟩)
   rw[m4l,show h=h-4+4 by omega]
   exact m4k α _ ht
theorem m34(α β:k){D YB:ℕ}(hF:F∈axa k base D YB):
  bhv α 158 0 (aHn α β F)∈m4d α:=by
 simpa only[map_one,one_mul] using
  igi (fun h _ _ _ _ ht=>m4m α h ht) β hF 1
theorem m4c(α β:k){D YB:ℕ}(hF:F∈axa k (side 158) D YB):
  m4b α (aHn α β F)∈m4d α:=by
 simpa only[map_one,one_mul] using
  igi (fun h _ _ _ _ ht=>m4u α h ht) β hF 1
theorem m4f(α β:k){D YB:ℕ}(hF:F∈axa k (side 158) D YB)(j:ℕ):
  bhv α 158 0 (aGg α^j*aHn α β F)∈m0Y.ayn α (side 158):=by
 have hm:=igi (T:=side 158) (fun h _ _ _ _ ht=>m0Y.bf6 α h ht)
  β hF (aGn α^j)
 rw[map_pow cc] at hm
 exact hm
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev m30(k:Type) [Field k] (A D:ℕ):= ↥(axa k base D (158*A))
abbrev m31(k:Type) [Field k] (A D:ℕ):= ↥(axa k (side 158) D (158*A-D))
abbrev Candidates(k:Type) [Field k] (A D:ℕ):=
 m30 k A D×(Fin 6→m31 k A D)
abbrev At(α:k):=
 ↥(m4d α)×(Fin 5→ ↥(m0Y.ayn α (side 158)))
def capacity(A D:ℕ):=
 m2i base D (158*A)+6*m2i (side 158) D (158*A-D)
def aDc:=Fintype.card m32+5*(side 158).aav 0
theorem m4e(k M N:Type)[Field k][AddCommGroup M][Module k M]
  [Module.Finite k M][AddCommGroup N][Module k N][Module.Finite k N](n:ℕ):
  finrank k (M×(Fin n→N))=finrank k M+n*finrank k N:=by
 letI:Module.Free k M:=Module.Free.of_divisionRing k M
 letI:Module.Free k N:=Module.Free.of_divisionRing k N
 letI:Module.Free k (Fin n→N):=Module.Free.of_divisionRing k (Fin n→N)
 rw[Module.finrank_prod,Module.finrank_pi_fintype]
 simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
theorem m36(k:Type)[Field k](A D:ℕ):
  finrank k (Candidates k A D)=capacity A D:=by
 exact(m4e k (m30 k A D) (m31 k A D) 6).trans
  (congrArg₂ Nat.add (m2e k base D (158*A))
   (congrArg (6 * ·) (m2e k (side 158) D (158*A-D))))
theorem m33(α:k):
  finrank k (At α)≤aDc:=by
 exact(m4e k (m4d α) (m0Y.ayn α (side 158)) 5).le.trans
  (Nat.add_le_add (m35 α) (Nat.mul_le_mul_left _ (m2h α (side 158) rfl)))
variable{A D:ℕ}
def left(α β:k):Candidates k A D →ₗ[k] ahI k:=
 (transfer α β).comp ((axa k base D (158*A)).subtype.comp (LinearMap.fst ..))
def right(α β:k)(i:Fin 6):Candidates k A D →ₗ[k] ahI k:=
 (transfer α β).comp ((axa k (side 158) D (158*A-D)).subtype.comp
  ((LinearMap.proj i:(Fin 6→m31 k A D) →ₗ[k] m31 k A D).comp (LinearMap.snd ..)))
def first(α β:k):Candidates k A D →ₗ[k] m0Y.Output α 158:=
 (bhv α 158 0).comp (left α β)+(m4b α).comp (right α β 0)
def d5e(α β:k)(i:Fin 5):Candidates k A D →ₗ[k] m0Y.Output α 158:=
 (bhv α 158 0).comp
  (right α β i.succ-(LinearMap.mulLeft k (aGg α^(i.val+1))).comp (right α β 0))
theorem m37(α β:k)(x:Candidates k A D):
  first α β x∈m4d α:=
 Submodule.add_mem _ (m34 α β x.1.property) (m4c α β (x.2 0).property)
theorem m39(α β:k)(i:Fin 5)(x:Candidates k A D):
  d5e α β i x∈m0Y.ayn α (side 158):=by
 change bhv α 158 0 (aHn α β (x.2 i.succ).val -
  aGg α^(i.val+1)*aHn α β (x.2 0).val)∈_
 rw[map_sub]
 have h:=m4f α β (x.2 i.succ).property 0
 rw[pow_zero,one_mul] at h
 exact Submodule.sub_mem _ h (m4f α β (x.2 0).property _)
def collect(α β:k):Candidates k A D →ₗ[k] At α:=
 ((first α β).codRestrict (m4d α) (m37 α β)).prod
  (LinearMap.pi fun i=>(d5e α β i).codRestrict _ (m39 α β i))
structure Matches(α β:k) (F:ahI k) (G:Fin 6→ahI k):Prop where
 main:∀y:ahI k,aGg α^158∣aHn α β F+(xx 3+aGg α^6*y)*aHn α β (G 0)
 tail:∀i:Fin 5,aGg α^158∣aHn α β (G i.succ)-aGg α^(i.val+1)*aHn α β (G 0)
theorem m38(α β:k)(x:Candidates k A D)(y:ahI k):
  first α β x y=project α 158
   (aHn α β x.1.val+(xx 3+aGg α^6*y)*aHn α β (x.2 0).val):=by
 simp only[first,LinearMap.add_apply,Pi.add_apply,LinearMap.comp_apply,m4b,
  m0Y.bhv,LinearMap.pi_apply,LinearMap.mulLeft_apply,pow_zero,one_mul,map_add]
<;>rfl
theorem m4a(α β:k)(i:Fin 5)(x:Candidates k A D):
  d5e α β i x 0=project α 158
   (aHn α β (x.2 i.succ).val-aGg α^(i.val+1)*aHn α β (x.2 0).val):=by
 simp only[d5e,LinearMap.sub_apply,LinearMap.comp_apply,m0Y.bhv,
  LinearMap.pi_apply,LinearMap.mulLeft_apply,pow_zero,one_mul]
<;>rfl
theorem matched(α β:k)(x:Candidates k A D)(hx:collect α β x=0):
  Matches α β x.1.val (fun i=>(x.2 i).val):=by
 constructor
 · intro y
   have h:first α β x=0:=congrArg (fun z:At α=>z.1.val) hx
   exact aGV.mp ((m38 α β x y).symm.trans (congrFun h y))
 · intro i
   have h:d5e α β i x=0:=congrArg (fun z:At α=>(z.2 i).val) hx
   exact aGV.mp ((m4a α β i x).symm.trans (congrFun h 0))
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (bhu:262144*aDc<capacity A D):
  ∃(F:ahI k) (G:Fin 6→ahI k),F∈axa k base D (158*A) ∧
   (∀j,G j∈axa k (side 158) D (158*A-D))∧(F≠0∨ ∃j,G j≠0) ∧
   ∀i,Matches (pin i) (msg i) F G:=by
 by_contra he
 have hk (x:Candidates k A D) (_:x∈(⊤ : Submodule k (Candidates k A D)))
   (hx:∀i,collect (pin i) (msg i) x=0):
   x∈(⊥ : Submodule k (Candidates k A D)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨x.1.val,fun j=>(x.2 j).val,x.1.property,
   fun j=>(x.2 j).property,?_,fun i=>matched _ _ x (hx i)⟩
  by_contra! h
  exact h₀ (Prod.ext (Subtype.ext h.1) (funext fun j=>Subtype.ext (h.2 j)))
 letI:∀i:ι,AddCommGroup (At (pin i)):=
  fun i=>inferInstanceAs (AddCommGroup (At (pin i)))
 let:∀i:ι,Module k (At (pin i)):=
  fun i=>inferInstanceAs (Module k (At (pin i)))
 have H:=aHb (k:=k) (M:=Candidates k A D) (V:=⊤) (W:=⊥) (I:=ι)
  (P:=fun i=>At (pin i)) (fun i=>collect (pin i) (msg i)) hk
 simp only[finrank_bot,Nat.add_zero,finrank_top,m36] at H
 have ht:=H.trans (sum_le_sum (fun i _=>
  (Submodule.finrank_le _).trans (m33 (pin i))))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 exact bhu.not_ge ht
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem m2m(T:m0Y)(YB:ℕ)(f:ℕ→ℕ)
  (ht:∀d:ℕ,d<T.W/3+1→T.m2y 0 (gcP T 132167 YB) d=f d):
  m2i T 132167 YB=loop f (T.W/3+1):=by
 rw[←hGB T _ _ (by decide)]
 unfold rows
 rw[loop_eq,loop_eq]
 exact sum_congr rfl fun d hd=>ht _ (mem_range.mp hd)
def ieg:List (List ℕ):=[
[0x6fffffffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6bfffffffffffffffffffffffff,0x6abfffffffffffffffffffffff,0x56abfffffffffffffffffffff,0x156aaaaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaa,393530540239137101141,1537228672809129301,6004799503160661,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6ffffffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6bffffffffffffffffffffffff,0x6abffffffffffffffffffffff,0x56abffffffffffffffffffff,0x156aaaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaaa,6321084302591139687082,24595658764946068821,96076792050570581,375299968947541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6fffffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6bfffffffffffffffffffffff,0x6abfffffffffffffffffffff,0x56abfffffffffffffffffff,0x156aaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaa,395067768911946230442,1537228672809129301,6004799503160661,23456248059221,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6ffffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6bffffffffffffffffffffff,0x6abffffffffffffffffffff,0x56abffffffffffffffffff,0x156aaaaaaaaaaaaaaaaaa,6321084302591139687082,24691735556996639402,96076792050570581,375299968947541,1466015503701,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6fffffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6bfffffffffffffffffffff,0x6abfffffffffffffffffff,0x56abfffffffffffffffff,0x156aaaaaaaaaaaaaaaaa,395067768911946230442,1543233472312289962,6004799503160661,23456248059221,91625968981,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6ffffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6bffffffffffffffffffff,0x6abffffffffffffffffff,0x56abffffffffffffffff,6321084302591139687082,24691735556996639402,96452092019518122,375299968947541,1466015503701,5726623061,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6fffffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6bfffffffffffffffffff,0x6abfffffffffffffffff,0x56abfffffffffffffff,395067768911946230442,1543233472312289962,6028255751219882,23456248059221,91625968981,357913941,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x6ffffffffffffffffffffffffffff,0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6bffffffffffffffffff,0x6abffffffffffffffff,1598813896513545043967,24691735556996639402,96452092019518122,376765984451242,1466015503701,5726623061,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,22369621,5592405,1398101,349525,87381,21845,5461,0,0,0],
[0x6fffffffffffffffffffffffffff,0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6bfffffffffffffffff,1969189929868494635007,99925868532096565247,1543233472312289962,6028255751219882,23547874028202,91625968981,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,357913941,89478485,22369621,5592405,1398101,349525,87381,21845,1365,0,0],
[0x6ffffffffffffffffffffffffff,0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,1992248359960631574527,123074370616780914687,6245366783256035327,96452092019518122,376765984451242,1471742126762,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,87381,5461,0,0,0],
[0x6fffffffffffffffffffffffff,0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,124515522497539473407,7692148163548807167,390335423953502207,6028255751219882,23547874028202,366861789866,366503875925,366503875925,366503875925,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,21845,0,0,0],
[0x6ffffffffffffffffffffffff,0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,7782220156096217087,480759260221800447,24395963997093887,376765984451242,5869788637866,5864151493290,5864151493290,1466104982186,366593354410,91715447466,22995970730,5816101546,1521134250,380283562,95070890,23767722,5941930,1485482,109226,10922,0,0,0],
[0x6fffffffffffffffffffffff,0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,8070450532247928831,486388759756013567,30047453763862527,1524747749818367,93916618205866,23457679714986,5865493670570,1467447159466,367935531690,93057624746,24338148010,6084537002,1521134250,380283562,95070890,23767722,5941930,436906,43690,2730,0,0],
[0x6ffffffffffffffffffffff,0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,30399297484750847,1877965860241407,95296734363647,23479154551466,5886968507050,1488921995946,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,23767722,1747626,174762,10922,0,0,0],
[0x6fffffffffffffffffffff,0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1899956092796927,117372866265087,23823109849087,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,6990506,699050,43690,0,0,0],
[0x6ffffffffffffffffffff,0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,118747255799807,24927990185983,6230655369215,1557730951167,389499846655,97442070527,24427626495,6106906623,1526726655,381681663,28311551,2883583,196607,16383,0,0,0],
[0x6fffffffffffffffffff,0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25013889531903,6231997546495,1559073128447,390842023935,97710505983,24427626495,6106906623,1526726655,113246207,11534335,786431,65535,4095,0,0],
[0x6ffffffffffffffffff,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,97710505983,24427626495,6106906623,452984831,46137343,3145727,262143,16383,1023,0,0],
[2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,97710505983,24427626495,1811939327,184549375,12582911,1048575,65535,4095,255,0],
[129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,97710505983,7247757311,738197503,50331647,4194303,262143,16383,1023,63,0],
[8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,28991029247,2952790015,201326591,16777215,1048575,65535,4095,255,0],
[504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,115964116991,11811160063,805306367,67108863,4194303,262143,16383,1023,0,0],
[31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,463856467967,47244640255,3221225471,268435455,16777215,1048575,65535,4095,0,0],
[1970324836974591,123145302310911,25288767438847,1855425871871,188978561023,12884901887,1073741823,67108863,4194303,262143,16383,0,0,0],
[123145302310911,7696581394431,755914244095,51539607551,4294967295,268435455,16777215,1048575,65535,0,0,0],
[3298534883327,206158430207,17179869183,1073741823,67108863,4194303,262143,0,0,0,0],
[68719476735,4294967295,268435455,16777215,1048575,0,0,0,0],
[1073741823,67108863,4194303,0,0,0,0,0],
[16777215,0,0,0,0,0],
[0,0,0,0,0],
[0,0,0],
[0,0]]
def ies:List (List ℕ):=[
[0x1bfffffffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1abffffffffffffffffffffff,0x16aaaaaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaaa,6296488643826193618261,24595658764946068821,96076792050570581,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x1bffffffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1abfffffffffffffffffffff,0x16aaaaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaa,393530540239137101141,1537228672809129301,6004799503160661,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x1bfffffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1abffffffffffffffffffff,0x16aaaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaaa,6321084302591139687082,24595658764946068821,96076792050570581,375299968947541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x1bffffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1abfffffffffffffffffff,0x16aaaaaaaaaaaaaaaaaaa,0x156aaaaaaaaaaaaaaaaa,395067768911946230442,1537228672809129301,6004799503160661,23456248059221,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x1bfffffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1abffffffffffffffffff,0x16aaaaaaaaaaaaaaaaaa,6321084302591139687082,24691735556996639402,96076792050570581,375299968947541,1466015503701,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x1bffffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1abfffffffffffffffff,6690019184065330719402,395067768911946230442,1543233472312289962,6004799503160661,23456248059221,91625968981,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0x1bfffffffffffffffffffffffffff,0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,7895206463547688091647,418126199004083169962,24691735556996639402,96452092019518122,375299968947541,1466015503701,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,87381,0,0,0,0],
[0x1bffffffffffffffffffffffffff,0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,493450403971730505727,26132887437755198122,1543233472312289962,6028255751219882,23456248059221,366503875925,366503875925,366503875925,366503875925,366503875925,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,21845,0,0,0],
[0x1bfffffffffffffffffffffffff,0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,30840650248233156607,1633305464859699882,96452092019518122,376765984451242,5864062014805,5864062014805,5864062014805,5864062014805,1466015503701,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,87381,0,0,0,0],
[0x1bffffffffffffffffffffffff,0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,1927540640514572287,102081591553731242,6028255751219882,93916618205866,93824992236885,23456248059221,5864062014805,1466015503701,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,349525,0,0,0,0],
[0x1bfffffffffffffffffffffff,0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,120471290032160767,6380099472108202,376765984451242,93847898729130,23479154551466,5886968507050,1488921995946,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,23767722,1747626,174762,0,0,0,0],
[0x1bffffffffffffffffffffff,0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7529455627010047,398756217006762,94191496112810,23822751935146,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,6990506,699050,43690,0,0,0],
[0x1bfffffffffffffffffffff,0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,470590976688127,99689054251690,24922263562922,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,27962026,2796202,174762,0,0,0,0],
[0x1bffffffffffffffffffff,0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,99780680220671,24922263562922,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,111848106,11184810,699050,0,0,0,0],
[0x1bfffffffffffffffffff,0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,24945170055167,6253472382975,1563368095743,390842023935,97710505983,24427626495,6106906623,452984831,46137343,3145727,262143,0,0,0,0],
[0x1bffffffffffffffffff,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,390842023935,97710505983,24427626495,1811939327,184549375,12582911,1048575,65535,0,0,0],
[8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,390842023935,97710505983,7247757311,738197503,50331647,4194303,262143,16383,0,0,0],
[516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,390842023935,28991029247,2952790015,201326591,16777215,1048575,65535,0,0,0],
[32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,115964116991,11811160063,805306367,67108863,4194303,262143,0,0,0,0],
[2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,463856467967,47244640255,3221225471,268435455,16777215,1048575,0,0,0,0],
[126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,1855425871871,188978561023,12884901887,1073741823,67108863,4194303,0,0,0,0,0],
[7881299347898367,492581209243647,101155069755391,7421703487487,755914244095,51539607551,4294967295,268435455,16777215,0,0,0,0,0],
[492581209243647,30786325577727,3023656976383,206158430207,17179869183,1073741823,67108863,0,0,0,0,0,0],
[13194139533311,824633720831,68719476735,4294967295,268435455,0,0,0,0,0,0],
[274877906943,17179869183,1073741823,0,0,0,0,0,0,0],
[4294967295,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0],
[0,0,0,0,0],
[0,0,0,0],
[0,0],
[0]]
theorem m2o{z:m2l}(f:m2l→ℕ){xs:List m2l}(hx:z∈xs):
  f (m2n f xs)≤f z:=by
 induction xs with
 | nil=>simp at hx
 | cons a xs ih=>
  rw[m2n]
  rw[List.mem_cons] at hx
  rcases hx with rfl|hx
  · split
    · exact le_rfl
    · omega
  · have hn:=List.ne_nil_of_mem hx
    have h:=ih hx
    split
    · rename_i he;exact(he.resolve_left hn).trans h
    · exact h
def m2x(T:m0Y)(b c d:ℕ):=
 let u:=if T.W=95 then ieg else ies
 let z:=(((u[d]?.getD [])[c]?.getD 0) >>> (2*b))%4
 T.m2j[z]?.getD (0,0)
def aeN(T:m0Y)(b c d:ℕ):=
 let x:=m2x T b c d
 if x∈T.bhC 0 c d then T.m2w 0 b c d x else T.cost 0 b c d
theorem m2v(T:m0Y)(b c d:ℕ):
  T.cost 0 b c d≤aeN T b c d:=by
 unfold aeN
 dsimp only
 split
 · exact m2o _ ‹_›
 · exact le_rfl
theorem m2p(T:m0Y)(f:ℕ→ℕ)
  (ht:∀d:ℕ,d<T.W/3+1→T.m2y 0 (aeN T) d=f d):
  T.aav 0≤loop f (T.W/3+1):=by
 rw[←m0Y.a5q]
 unfold rows
 rw[loop_eq,loop_eq]
 refine sum_le_sum fun d hd=> ?_
 rw[←ht d (mem_range.mp hd),m0Y.m2y]
 simp only[Nat.sub_zero,Nat.mul_zero]
 split
 · rw[loop_eq,loop_eq]
   refine sum_le_sum fun c _=> ?_
   rw[loop_eq,loop_eq]
   refine sum_le_sum fun b _=> ?_
   unfold m0Y.clipped
   split
   · exact m2v ..
   · exact le_rfl
 · exact le_rfl
theorem m2r(f:ℕ→ℕ)
  (ht:∀d:ℕ,d<31→(side 158).m2y 0 m2s d=f d):
  m2u=loop f 31:=by
 rw[←m2t]
 unfold rows
 rw[loop_eq,loop_eq]
 exact sum_congr rfl fun d hd=>ht _ (mem_range.mp hd)
theorem m2q
  (hf:m2i base 132167 (158*178276)=50348673646019∧base.aav 0≤192618437)
  (hg:m2i (side 158) 132167 (158*178276-132167)=42938160339445 ∧
   (side 158).aav 0≤166158143∧(side 148).aav 0≤141654813 ∧
   m2u=9777044):
  262144*aDc<capacity 178276 132167:=by
 unfold aDc capacity
 rw[m2z,hf.1,hg.1,hg.2.2.2]
 omega
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem m4Y{R:Type} [CommRing R](v:R)(n N:ℕ)(f:ℕ→R):
  v^n∣ -∑i∈range N,f i*(-v)^(n+i):=by
 rw[dvd_neg]
 refine Finset.dvd_sum ?_
 intro i hi
 rw[neg_pow,pow_add v]
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
section
open Polynomial
theorem m4Z(α:k)(P:Polynomial k)(n:ℕ):
  aGn α^n∣(∑j∈range n,hasseDeriv j P*(-aGn α)^j)-Polynomial.C (P.eval α):=by
 let U:=taylor (Polynomial.X:Polynomial k) (P.map Polynomial.C)
 have hc (i:ℕ):U.coeff i=hasseDeriv i P:=by
  dsimp[U]
  rw[taylor_coeff,hasseDeriv_map,Polynomial.eval_map,Polynomial.eval₂_C_X]
 have he:U.eval (-aGn α)=Polynomial.C (P.eval α):=by
  have h: -aGn α+Polynomial.X=Polynomial.C α:=by unfold aGn;ring
  dsimp[U]
  rw[taylor_eval,h,eval_map_apply]
 have hs:U.natDegree<n+(U.natDegree+1):=by omega
 rw[←he,eval_eq_sum_range' hs,Finset.sum_range_add]
 simp_rw [hc]
 rw[←sub_sub,sub_self,zero_sub]
 exact m4Y (aGn α) n (U.natDegree+1) (fun i=>hasseDeriv (n+i) P)
end
def gUG(P:Polynomial k)(i:ℕ):Polynomial k:=
 -((-1)^(4+i))*Polynomial.hasseDeriv (4+i) P
theorem m3V(P:Polynomial k)(i:ℕ):
  (gUG P i).natDegree≤P.natDegree:=by
 apply Polynomial.natDegree_mul_le.trans
 rw[Polynomial.natDegree_neg]
 have he:((-1:Polynomial k)^(4+i)).natDegree≤0:=by
  simpa using Polynomial.natDegree_pow_le (p:=(-1:Polynomial k)) (n:=4+i)
 exact(Nat.add_le_add he (Polynomial.natDegree_hasseDeriv_le P (4+i))).trans
  (by rw[Nat.zero_add];exact Nat.sub_le _ _)
theorem m4X(P:Polynomial k):
  2*Polynomial.hasseDeriv 2 P=state P 2 ∧
  6*Polynomial.hasseDeriv 3 P=state P 3:=by
 have he (j:ℕ):=congrFun (@Polynomial.factorial_smul_hasseDeriv k _ j) P
 constructor
 · simpa[state,LinearMap.smul_apply,nsmul_eq_mul,Function.iterate_succ_apply',
    Nat.factorial] using he 2
 simpa[state,LinearMap.smul_apply,nsmul_eq_mul,Function.iterate_succ_apply',
  Nat.factorial] using he 3
variable[CharP k 2130706433]
theorem m4E(α:k)(P:Polynomial k)(y:Coord→ Polynomial k)
  (h₁:state P 0=Polynomial.C (P.eval α) +
   (aGn α*y 0+aGn α^2*y 1+aGn α^3*y 2+aGn α^4*y 3))
  (h₂:state P 1=y 0)(h₃:state P 2= -2*y 1)(h₄:state P 3=6*y 2):
  aGn α^6∣y 3 - ∑i:Fin 6,aGn α^i.val*gUG P i.val:=by
 obtain⟨hD,hE⟩:=m4X P
 have h6:(6:Polynomial k)≠0:=(aI7 (RingHom.id (Polynomial k))).ne_zero
 have h₂':Polynomial.hasseDeriv 1 P=y 0:=by rw[Polynomial.hasseDeriv_one'];exact h₂
 have h₃':Polynomial.hasseDeriv 2 P= -y 1:=by
  apply mul_left_cancel₀ h6
  linear_combination 3*hD+3*h₃
 have h₄':Polynomial.hasseDeriv 3 P=y 2:=mul_left_cancel₀ h6 (hE.trans h₄)
 change P=_ at h₁
 have h:=m4Z α P (4+6)
 rw[Finset.sum_range_add] at h
 have hj: ∑j∈range 6,Polynomial.hasseDeriv (4+j) P*(-aGn α)^(4+j) =
   -(aGn α^4) * ∑i:Fin 6,aGn α^i.val*gUG P i.val:=by
  rw[←Fin.sum_univ_eq_sum_range (fun j=>Polynomial.hasseDeriv (4+j) P*(-aGn α)^(4+j)),mul_sum]
  refine sum_congr rfl fun i _=> ?_
  rw[gUG,neg_pow,pow_add (aGn α)]
  ring
 rw[hj] at h
 have hi: ∑j∈range 4,Polynomial.hasseDeriv j P*(-aGn α)^j =
   Polynomial.C (P.eval α)+aGn α^4*y 3:=by
  rw[Finset.sum_range_succ _ 3,Finset.sum_range_succ _ 2,
   Finset.sum_range_succ _ 1,Finset.sum_range_one,Polynomial.hasseDeriv_zero',h₂',h₃',h₄']
  linear_combination h₁
 rw[hi,pow_add (aGn α)] at h
 apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show aGn α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
 convert h using 1
 ring
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem combine{R:Type} [CommRing R](t F z:R)(G W:Fin 6→R)
  (hm:t^158∣F+z*G 0)
  (hh:t^158∣t^6*G 0)
  (hz:t^6∣z - ∑i:Fin 6,t^i.val*W i)
  (ht:∀i:Fin 6,t^158∣G i-t^i.val*G 0):
  t^158∣F + ∑i:Fin 6,W i*G i:=by
 have adj:t^158∣(z - ∑i:Fin 6,t^i.val*W i)*G 0:=
  hh.trans (mul_dvd_mul hz (dvd_refl _))
 have hs:t^158∣ ∑i:Fin 6,W i*(G i-t^i.val*G 0):=
  Finset.dvd_sum fun i _=>dvd_mul_of_dvd_right (ht i) (W i)
 have he: ∑i:Fin 6,W i*(G i-t^i.val*G 0) =
   (∑i:Fin 6,W i*G i)-(∑i:Fin 6,t^i.val*W i)*G 0:=by
  rw[Finset.sum_mul,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _=>by ring
 rw[he] at hs
 convert dvd_add (dvd_sub hm adj) hs using 1
 ring
variable{Gv:Fin 6→ahI k}{P:Polynomial k}
def mFA(P:Polynomial k)(F:ahI k)(Gv:Fin 6→ahI k):Polynomial k:=
 eval (state P) F + ∑i:Fin 6,gUG P i.val*eval (state P) (Gv i)
variable[CharP k 2130706433]
theorem read(hp:P.eval α=β)(hs:Matches α β F Gv):
  aGn α^158∣mFA P F Gv:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (aI9 α P).output (aI7 (RingHom.id (Polynomial k)))
 have ht (U:ahI k):eval y (aHn α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[aHo,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,aHp,eval_X]
   congr 1
   fin_cases i<;>simp[aGe,aGg,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have tail (i:Fin 6):
   aGn α^158∣eval (state P) (Gv i)-aGn α^i.val*eval (state P) (Gv 0):=by
  cases i using Fin.cases with
  | zero=>simp
  | succ i=>
   have h:=map_dvd (eval y) (hs.tail i)
   simp only[map_pow,aGg,eval_C,map_sub,map_mul,ht] at h
   exact h
 have main (x:ahI k):
   aGn α^158∣eval (state P) F +
   (y 3+aGn α^6*eval y x)*eval (state P) (Gv 0):=by
  have h:=map_dvd (eval y) (hs.main x)
  simp only[map_pow,aGg,eval_C,map_add,map_mul,eval_X,ht] at h
  exact h
 have hz:=main 0
 have ho:=main 1
 rw[map_zero,mul_zero,add_zero] at hz
 rw[map_one,mul_one,add_mul,←add_assoc] at ho
 have hh:=dvd_sub ho hz
 rw[add_sub_cancel_left] at hh
 exact combine (aGn α) (eval (state P) F) (y 3) (fun i=>eval (state P) (Gv i))
  (fun i=>gUG P i.val) hz hh (m4E α P y h₁ h₂ h₃ h₄) tail
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open ProximityPrize.Benchmark abk.Protocol
variable{Gv:Fin 6→ahI k}{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433]
theorem vanishing(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167)
  (hF:altitude 132167 F<158*178276)
  (hG:∀j,altitude 132167 (Gv j)<158*178276-132167)
  (h:∀i,Matches (aSW ρ i) (word ρ fam i) F Gv)
  (hz:z∈fam.aaR):
  mFA ((fam.g z).map ρ) F Gv=0:=by
 let P:=(fam.g z).map ρ
 have hd:P.natDegree≤132167:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 by_contra hn
 obtain⟨s,hs,hq⟩:=aTj ρ fam hz
 have hb:=aLh (J:=s) (μ:=fun _=>158) (aTl ρ) hn
  (fun i hi=>hI3.read (hq i hi) (h i))
 rw[sum_const,smul_eq_mul] at hb
 have ha:(mFA P F Gv).natDegree≤158*178276-1:=by
  unfold mFA
  apply(Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact(aKZ hd F).trans (by omega)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have:=hG i
  exact Polynomial.natDegree_mul_le.trans
   ((Nat.add_le_add ((m3V P i.val).trans hd) (aKZ hd (Gv i))).trans (by omega))
 have hc:=hb.trans ha
 omega
structure Result(ρ:K →+* k) (fam:Family) (F:ahI k) (Gv:Fin 6→ahI k):Prop where
 akE:F≠0∨ ∃j,Gv j≠0
 main:F.totalDegree≤213∧Raw.index F≤95
 aay:∀j,(Gv j).totalDegree≤212∧Raw.index (Gv j)≤90
 fh:altitude 132167 F<158*178276
 gh:∀j,altitude 132167 (Gv j)<158*178276-132167
 akt:∀z∈fam.aaR,mFA ((fam.g z).map ρ) F Gv=0
theorem m3U(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167)
  (hs:262144*aDc<capacity 178276 132167):
  ∃F Gv,Result ρ fam F Gv:=by
 obtain⟨F,Gv,hF,hG,ne,hit⟩:=
  interpolate (aSW ρ) (word ρ fam) IRSProfile.card_index hs
 have hf:=(aGA (by decide:0<158*178276)).mp
  (m2f (T:=base) hF)
 have hg (i:Fin 6):=(aGA (by decide:0<158*178276-132167)).mp
  (m2f (T:=side 158) (hG i))
 have height (i:Fin 6):=(hg i).2
 exact⟨F,Gv,ne,aF7.mp (aFB le_rfl le_rfl (by decide:28≤95) hf.1),
  fun j=>aF7.mp (aFB le_rfl le_rfl (by decide:25≤90) (hg j).1),
  hf.2,height,fun _ hz=>vanishing ρ fam fit hf.2 height hit hz⟩
end aaa.adI.hI3
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.hI3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM Mix Mix.m0Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open ProximityPrize.Benchmark abk.Protocol
variable{Gv:Fin 6→ahI k}{fam:Family}{ρ:K →+* k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {δ:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "jets" => ajD E ρ fam
def scale(E:Type)[Field E](i:ℕ):E:=
 -((-1)^(4+i))/(Nat.factorial (4+i):E)
variable[CharP E 2130706433]
theorem m3i(E:Type)[Field E][CharP E 2130706433](i:Fin 6):
  (Nat.factorial (4+i.val):E)≠0:=by
 apply(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
 exact Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos _) (by fin_cases i<;>decide)
theorem m3k(E:Type)[Field E][CharP E 2130706433](i:Fin 6):
  scale E i.val≠0:=
 div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (m3i E i)
theorem m3j(hd:afS k δ)(P:Polynomial k)(i:ℕ):
  (δ:E→E)^[i+1] (point E P 3) =
   ν ((Polynomial.derivative:Polynomial k→ Polynomial k)^[4+i] P):=by
 induction i with
 | zero=>
  change δ (ν (state P 3))=_
  rw[hd]
  rfl
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,hd,Nat.add_succ,Function.iterate_succ_apply']
theorem m3l(hd:afS k δ)(P:Polynomial k)(i:Fin 6):
  ν (gUG P i.val)=(δ:E→E)^[i.val+1] (point E P 3)*scale E i.val:=by
 rw[m3j hd,←Polynomial.factorial_smul_hasseDeriv]
 rw[LinearMap.smul_apply,nsmul_eq_mul,gUG,scale,map_mul,map_neg,map_pow,map_neg,
  map_one,map_mul,map_natCast]
 have h:=m3i E i
 field_simp
<;>ring
def toCoeff(E:Type)[Field E][Algebra (Polynomial k) E](Gv:Fin 6→ahI k)(j:ℕ):
  MvPolynomial Coord E:=
 if h:j<6 then MvPolynomial.C (scale E j)*MvPolynomial.map (algebraMap (Polynomial k) E) (Gv ⟨j,h⟩) else 0
structure hIZ(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E] (jets₀:K→ Coord→E)
  (aaR:Finset K)(P:MvPolynomial Coord E)(Q:ℕ→MvPolynomial Coord E):Prop where
 akE:P≠0∨ ∃j,j<6∧Q j≠0
 lhs:P.totalDegree≤213∧abo Fin.val 95 P
 rhs:∀j,(Q j).totalDegree≤212∧abo Fin.val 90 (Q j)
 stop:∀j,6≤j→Q j=0
 akt:∀(d:Derivation ℤ E E),afS k d →
  ∀z∈aaR,eval (jets₀ z) P + ∑i∈range 6,
   (d:E→E)^[i+1] (jets₀ z 3)*eval (jets₀ z) (Q i)=0
theorem m3h(P:ahI k)(h:Raw.index P≤u):
  abo Fin.val u (toE P):=by
 rw[←ajo (E:=E)] at h
 exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans h
theorem Result.toField(h:Result ρ fam F Gv):
  hIZ k E jets fam.aaR (toE F) (toCoeff E Gv):=by
 refine⟨?_,?_,?_,?_,?_⟩
 · have nz (H:ahI k) (hn:H≠0):toE H≠0:=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _
     (IsFractionRing.injective (Polynomial k) E))).mpr hn
   rcases h.akE with hf|⟨i,hi⟩
   · exact Or.inl (nz F hf)
   right
   refine⟨i.val,i.isLt,?_⟩
   rw[toCoeff,dif_pos i.isLt]
   exact mul_ne_zero (C_ne_zero.mpr (m3k E i)) (nz _ hi)
 · rw[ajn]
   exact⟨h.main.1,m3h F h.main.2⟩
 · intro j
   by_cases hj:j<6
   · rw[toCoeff,dif_pos hj]
     constructor
     · refine(totalDegree_mul ..).trans ?_
       rw[totalDegree_C,zero_add,ajn]
       exact(h.aay ⟨j,hj⟩).1
     exact((abo.const (w:=(Fin.val:Coord→ℕ)) (scale E j)).mul
      (m3h (E:=E) _ (h.aay ⟨j,hj⟩).2)).mono (by omega)
   rw[toCoeff,dif_neg hj]
   constructor
   · rw[totalDegree_zero];omega
   intro _ ha
   simp at ha
 · intro j hj
   rw[toCoeff,dif_neg (not_lt.mpr hj)]
 intro δ hd z hz
 let P:=(fam.g z).map ρ
 have he:=congrArg ν (h.akt z hz)
 rw[map_zero,mFA,map_add,map_sum] at he
 rw[←he,←Fin.sum_univ_eq_sum_range]
 congr 1
 · exact aK0 _ _
 refine sum_congr rfl fun i _=> ?_
 rw[toCoeff,dif_pos i.isLt,map_mul,eval_C,map_mul,m3l hd]
 change (δ:E→E)^[i.val+1] (point E P 3) *
   (scale E i.val*eval (point E P) (toE (Gv i))) =
  ((δ:E→E)^[i.val+1] (point E P 3)*scale E i.val)*ν (eval (state P) (Gv i))
 rw[aK0,mul_assoc]
end aaa.adI.hI3
end
end
