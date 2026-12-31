import ProximityPrize.SubmissionLower.JetGlobalRank
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Jet
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset
open scoped Classical
variable{k:Type} [Field k]{D:Polynomial k}
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
def reduced(D:Polynomial k):Polynomial k:=
 ∏α∈D.roots.toFinset,(Polynomial.X-Polynomial.C α)

theorem reduced_eq(D:Polynomial k):reduced D=polePart D (fun _=>1):=by
 simp only[reduced,polePart,factorLin,pow_one,factorSet]
 rw[←Finset.prod_coe_sort]

theorem reduced_ne(D:Polynomial k):reduced D≠0:=by
 rw[reduced_eq]
 exact polePart_ne _ _

theorem reduced_degree(D:Polynomial k):
  (reduced D).natDegree=D.roots.toFinset.card:=by
 rw[reduced_eq,polePart_degree]
 simp[factorSet]

theorem reduced_dvd(hd:D≠0)(hs:D.Splits):reduced D∣D:=by
 rw[reduced_eq]
 simpa using polePart_dvd (D:=D) (z:=fun _=>1) (u:=1)
  (fun i=>by rw[mul_one];exact factorOrd_pos D i)

theorem term_demote{A B:Polynomial k}{n:ℕ}(h:A^n∣B):
  A^n∣B.derivative*A:=by
 obtain⟨Q,rfl⟩:=h
 cases n with
 | zero=>simp
 | succ n=>
  rw[Polynomial.derivative_mul,Polynomial.derivative_pow_succ]
  refine⟨Polynomial.C (n+1:k)*A.derivative*Q+Q.derivative*A, ?_⟩
  rw[pow_succ]
  ring

theorem dvd_demote(hd:D≠0)(hs:D.Splits):
  D∣D.derivative*reduced D:=by
 obtain⟨u,hu,he⟩:=factorization hd hs
 conv=>lhs;rw[he]
 rw[hu.mul_left_dvd]
 apply Fintype.prod_dvd_of_coprime (s:=fun i=>factorLin D i^factorOrd D i)
  (fun i j hij=>(factor_pairwise D hij).pow)
 intro i
 have h:factorLin D i∣reduced D:=
  Finset.dvd_prod_of_mem (fun α=>Polynomial.X-Polynomial.C α) i.property
 exact(term_demote (Polynomial.pow_rootMultiplicity_dvd D i.val)).trans
  (mul_dvd_mul_left D.derivative h)
end Aster71.Jet
end
set_option Elab.async false
section
/-! Construct each regular contact triangle with its own set of designated grid hits. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

structure JetTrace(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:Axis k):Prop where
 positive:0<D.natDegree
 tight:D.natDegree≤1091
 toll:D.natDegree+D.roots.toFinset.card≤2118
 splits:D.Splits
 fits:Contact.Fits fam (131071+D.natDegree)
 sites:∀i,IsCoprime D (localX (grid ρ i))
 clean:IsCoprime D S.determinant
 residue:∀z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)

namespace JetTrace
variable(τ:JetTrace ρ fam D S)
include τ

theorem short:D.natDegree≤1091:=τ.tight.trans (by decide)
theorem wide:D.natDegree≤1091:=τ.short.trans (by decide)
theorem nonzero:D≠0:=fun he=>τ.positive.ne' (by rw[he,Polynomial.natDegree_zero])

theorem hit(hz:z∈fam.labels)(hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178305 ∧
   Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
    (131071+D.natDegree) (178305-(131071+D.natDegree)) δ 47234:=by
 obtain⟨J,hJ,hits⟩:=chosen ρ fam hz
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=regular_sum (grid_inj ρ) hp hits hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.short
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178305-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[locator_degree,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]

theorem cost_eq(ha:Biv.allowed (131071+D.natDegree)
  (altitude (131071+D.natDegree) H) m e)(hc:J.card=178305)(a:ℕ):
  limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a +
   e*(altitude (131071+D.natDegree) H+(178305-(131071+D.natDegree))) =
   m*J.card+D.natDegree*a:=by
 rw[hc,←Nat.add_sub_assoc ha.1]
 unfold limitAt
 have h:=ha.fee
 omega

end JetTrace
end Aster71.Swell
end
end


section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Jet
open Contact Banner
open scoped Classical
variable{k:Type} [Field k]{ι:Type}

def Passes(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)
  (D f₀ f₁ f₂:Polynomial k)(S:Axis k)(l χ:ℕ)(T:Labels k):Prop:=
 T.natDegree≤l∧(∀z i,congruent pin msg μ H (atLabel z i T)) ∧
  ∃Q:Labels k,Q.natDegree≤l ∧
   S.swap l T-Polynomial.C H*Q∈atPole D f₀ f₁ f₂ χ

theorem passes_curtail{pin msg:ι→k}{μ:ι→ℕ}{H:Form k}{A:Axis k}
  {S W:Submodule k (Labels k)}{l a w d n:ℕ}
  (D f₀ f₁ f₂:Polynomial k)(χ:ℕ)
  (hw:∀P∈W,P.natDegree≤l)
  (hs:S≤Banner.palette l (Banner.reserve pin msg μ H a w d n)):
  ∀T∈ @curtail k _ (Labels k) _ _ (atPole D f₀ f₁ f₂ χ) W S
   (LinearMap.mulLeft k (Polynomial.C H)) (A.swap l),
   Passes pin msg μ H D f₀ f₁ f₂ A l χ T:=by
 intro T ht
 obtain⟨hT,Q,hQ,h⟩:=(@in_curtail k _ (Labels k) _ _
  (atPole D f₀ f₁ f₂ χ) W S (LinearMap.mulLeft k (Polynomial.C H)) (A.swap l) T).mp ht
 have hp:=hs hT
 exact⟨(Banner.mem_palette.mp hp).1,fun z i=>(Banner.in_reserve.mp (Banner.label_mem hp z i)).2,
  Q,hw Q hQ,h⟩

theorem pay_refund(δ κ s t η a γ e b m N h χ:ℕ)
  (hx:s+δ=a+γ)(hk:κ≤δ)(hm:η≤t)
  (hb:b+e*(a+t+γ)=m*N+h*χ+e*κ):
  (s+η)+(δ-κ+(t-η))=(a+t+γ-κ)+0 ∧
  b+e*((a+t+γ-κ)+0)=m*N+h*χ:=by
 have hp:a+t+γ-κ+κ=a+t+γ:=by omega
 have he:e*(a+t+γ-κ)+e*κ=e*(a+t+γ):=by rw[←Nat.mul_add,hp]
 simp only[Nat.add_zero]
 constructor<;>omega

end Aster71.Jet
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}

variable{η:ι→ℕ}{t:ℕ}
variable{f₀ f₁ f₂ R₀:Polynomial k}{χ κ:ℕ}
theorem jet_credit(L δ γ u N h b s x y w:ℕ)
  (hs:s+δ=L+γ)(hb:b+e*(L+γ)=m*N+h*a)
  (hv:m*N≤y+e*s)(hf:h*a+y≤x+w*i)
  (ht:x+r<b+(g+u*δ)*j)(hj:g*j+w*i≤r)(hi:u*j≤e):False:=by
 rw[←hs,mul_add] at hb
 rw[add_mul,mul_right_comm u] at ht
 have h₁:=Nat.mul_le_mul_right δ hi
 omega

theorem charged_roots{r₀:Polynomial k}(hd:D≠0)(hr:r₀≠0)
  (hi:Function.Injective pin)
  (hs:∀i∈J,IsCoprime D (localX (pin i)))(hp:P≠0)
  (hh:∀i∈J,localX (pin i)^(μ i)∣P)(hv:D^m∣P*(D*r₀)^i):
  D.natDegree*m+(∑i∈J,μ i) ≤
   P.natDegree+(D.natDegree+r₀.natDegree)*i:=by
 have hn:=pow_ne_zero i (mul_ne_zero hd hr)
 have hg:=trial_roots hd hi hs (mul_ne_zero hp hn)
  (μ:=μ) (fun j hj=>dvd_mul_of_dvd_left (hh j hj) _) hv
 rwa[Polynomial.natDegree_mul hp hn,Polynomial.natDegree_pow,
  Polynomial.natDegree_mul hd hr,Nat.mul_comm i] at hg

namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem jet_cancel(hl:Lift P Z₀ (locator pin J) H γ g (ε*(δ-R₀.natDegree)) n A Q)
  (hκ:R₀.natDegree≤δ)
  (hd:D≠0)(hsp:D.Splits)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hf:Jet.Fits S D f₀ f₁ f₂)
  (hp:Jet.Passes pin msg (fun i=>m-e*(μ i+η i)) H D f₀ f₁ f₂ S l χ T)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*χ+e*R₀.natDegree)
  (hx:x.degree≤n)(h₁:g*x.degree+(D.natDegree+D.roots.toFinset.card)*i≤r)(h₂:ε*x.degree≤e):
  (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0:=by
 by_contra he
 have ht:=trial_height hl.depth hx
  (hl.height_all ctx.degree ctx.reach (by rw[locator_degree,ctx.count])) hhp z i he
 obtain⟨hT,hg₀,Q',hQ',ht'⟩:=hp
 have hg:=hg₀ z i
 have hv:=Jet.charged_pole (Jet.reduced_dvd hd hsp) (Jet.dvd_demote hd hsp) hc hf hr hz hl.depth hx hT hQ' ht' i
 have hu (j) (hj:j∈J):localX (pin j)^(m-e*(μ j+η j)) ∣
   (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact trial_grid hl.depth hx
   (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
 let ϑ:=δ-R₀.natDegree+(t-∑i∈J,η i)
 obtain⟨hx₀,hb'⟩:=Jet.pay_refund _ _ _ _ _ _ _ _ _ _ _ _ _ ctx.mass hκ hm hb
 rw[←sum_add_distrib] at hx₀
 have hh:=Nat.mul_le_mul_left ε (show δ-R₀.natDegree≤ϑ by unfold ϑ;omega)
 have hv':=Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
 rw[←Jet.reduced_degree] at h₁
 exact jet_credit _ _ _ _ _ _ _ _ _ _ _ hx₀ hb'
  (sum_shortfall J (fun i=>μ i+η i) e m)
  (charged_roots hd (Jet.reduced_ne D) ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂

theorem jet_here(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hn:R₀≠0)(hK:R₀∣D^p)
  (hJ:Jet.co R₀∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H))
  (hd:D≠0)(hsp:D.Splits)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hf:Jet.Fits S D f₀ f₁ f₂)
  (hp:Jet.Passes pin msg (fun i=>m-e*(μ i+η i)) H D f₀ f₁ f₂ S l χ T)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*χ+e*R₀.natDegree)
  (h₁:g*j+(D.natDegree+D.roots.toFinset.card)*i≤r)(h₂:ε*j≤e):
  Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)):=by
 have hcop:IsCoprime D (bundle pin J μ):=
  IsCoprime.prod_right fun i hi=>(hs i hi).pow_right
 have hk:=hcop.pow_left.of_isCoprime_of_dvd_left hK
 obtain⟨hκ,A,Q,hl⟩:=ctx.liftK hh he j hn hk
  (Jet.perturb_dvd hc hf hr hz' hJ)
  (Jet.perturb_dvd hc hf hr hz' (Jet.psi_partial hJ))
  (Jet.perturb_dvd hc hf hr hz' (Jet.psi_partial (Jet.psi_partial hJ)))
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.jet_cancel hl hκ hd hsp hz' hs hc hr hf hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem jet_triangle(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hn:R₀≠0)(hK:R₀∣D^p)
  (hJ:Jet.co R₀∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H))
  (hd:D≠0)(hsp:D.Splits)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hf:Jet.Fits S D f₀ f₁ f₂)
  (hp:Jet.Passes pin msg (fun i=>m-e*(μ i+η i)) H D f₀ f₁ f₂ S l χ T)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*χ+e*R₀.natDegree)
  (h₁:g*j+(D.natDegree+D.roots.toFinset.card)*i≤r)(h₂:ε*j≤e):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 exact ctx.jet_here hz hφ hh he hn hK hJ hd hsp hz' hs hc hr hf hp hhp hm hb h₁ h₂

end Hit
end Aster71.Sprig
end

end

section JetDrop
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}

variable{R₀ f₀ f₁ f₂:Polynomial k}{χ:ℕ}


theorem JetTrace.jet_further_rad(τ:JetTrace ρ fam D S)
  (_hh:PrimeCase fam jets R H)(hu:Raw.index H≤8)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H) m e+D.natDegree*χ+e*R₀.natDegree)
  (hn:R₀≠0)(hK:R₀∣D^p)
  (hJ:Jet.co R₀∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H))
  (hf:Jet.Fits S D f₀ f₁ f₂)
  (hV:∀T∈V,Jet.Passes (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   f₀ f₁ f₂ S l χ T)
  (hy:y∈fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+(D.natDegree+D.roots.toFinset.card)*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have he:b+e*(altitude (131071+D.natDegree) H+
   (178305-(131071+D.natDegree)))=m*J.card+D.natDegree*χ+e*R₀.natDegree:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 exact ctx.jet_triangle (η:=fun _=>0) (t:=0) hne hzero hu hε hn hK hJ τ.nonzero τ.splits (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) hf (hV _ hT.1) hT.2 (by simp) he h₁ h₂




end Aster71.Swell
end
end JetDrop
