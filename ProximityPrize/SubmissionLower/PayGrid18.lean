import ProximityPrize.SubmissionLower.Sides18
import ProximityPrize.SubmissionLower.Gather18
import ProximityPrize.SubmissionLower.Coins18
import ProximityPrize.SubmissionLower.Prime18
import ProximityPrize.SubmissionLower.WideScan18
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
/-- Representatives of the exceptional factors. No completeness hypothesis is
needed for the interpolation itself, so every nonempty subset is eligible. -/
structure Group(ρ:K →+* k) (fam:Family) (E:Type) [Field E] [Algebra (Polynomial k) E]
  (R:Form k)(S:Finset (Form k))(s:Sides):Prop where
 nonempty:S.Nonempty
 atom:∀H∈S,Atom R H
 disjoint:∀H∈S, ∀G∈S,H≠G→IsRelPrime (MvPolynomial.map (algebraMap (Polynomial k) E) H) (MvPolynomial.map (algebraMap (Polynomial k) E) G)
 full:∀H∈S,Full fam (fieldJet E ρ fam) (MvPolynomial.map (algebraMap (Polynomial k) E) H) H.totalDegree (Raw.index H) (hits fam (fieldJet E ρ fam) H)
 counted:∀H∈S, ∃n,(H.totalDegree,Raw.index H,n)∈s∧n≤(hits fam (fieldJet E ρ fam) H).card
theorem product_stats(h:∀H∈S,H≠0):
  prod18 S≠0∧(prod18 S).totalDegree=nac3 S∧Raw.index (prod18 S)=nab6 S ∧
  altitude 132145 (prod18 S)= ∑H∈S,altitude 132145 H:=by
 unfold prod18 nac3 nab6
 induction S using Finset.induction_on with
 | empty=>simp[Raw.index,Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 | @insert H S ht ih=>
  have hn:=h H (mem_insert_self ..)
  obtain⟨hp,hd,hu,ha⟩:=ih fun G hg=>h G (mem_insert_of_mem hg)
  rw[prod_insert ht,totalDegree_mul_of_isDomain hn hp,index_mul hn hp,altitude_mul hn hp,
   hd,hu,ha,sum_insert ht,sum_insert ht,sum_insert ht]
  exact⟨mul_ne_zero hn hp,rfl,rfl,rfl⟩
theorem product_precision(hs:S.Nonempty)(h:∀H∈S,Atom R H)(α β:k):
  ∃j,Precision α β (prod18 S) j∧j≤nac3 S+nab6 S:=by
 unfold prod18 nac3 nab6
 induction hs using Finset.Nonempty.cons_induction with
 | singleton H=>
  have ha:=h H (mem_singleton_self H)
  obtain⟨j,hj⟩:=precision_exists ha α β
  rw[prod_singleton,sum_singleton,sum_singleton]
  exact⟨j,hj,contact_bound ha hj.divides⟩
 | cons H S hn _ ih=>
  have ha:=h H (mem_cons.mpr (Or.inl rfl))
  obtain⟨j,hj⟩:=precision_exists ha α β
  obtain⟨l,hl,hm⟩:=ih fun G hg=>h G (mem_cons.mpr (Or.inr hg))
  rw[prod_cons,sum_cons,sum_cons]
  have:=contact_bound ha hj.divides
  exact⟨j+l,hj.times hl,by omega⟩
variable(g:Group ρ fam E R S s)
include g
theorem Group.stats:
  prod18 S≠0∧(prod18 S).totalDegree=nac3 S∧Raw.index (prod18 S)=nab6 S ∧
  altitude 132145 (prod18 S)= ∑H∈S,altitude 132145 H:=
 product_stats fun H hH=>(g.atom H hH).prime.ne_zero
theorem Group.height(pkt:Packet18 E ρ fam R env)
  (hq:∀b u n,(b,u,n)∈s→High18.Quote (117879^2) b u 303 132 n):
  altitude 132145 (prod18 S)≤(nac3 S+nab6 S)*178295:=by
 rw[g.stats.2.2.2,nac3,nab6,←sum_add_distrib,sum_mul]
 refine sum_le_sum fun H hH=> ?_
 obtain⟨n,hn,hc⟩:=g.counted H hH
 by_contra! hh
 have ht:=High18.tall_cost (g.atom H hH) (g.full H hH) env pkt.fits hh.le
 exact(ht.trans_lt (hq _ _ _ hn).basic).not_ge (Nat.cast_le.mpr hc)
theorem Group.combine(h:∀H∈S,H∣F):prod18 S∣F:=by
 refine Finset.prod_dvd_of_isRelPrime ?_ h
 intro H hH G hG hn
 apply(g.atom H hH).prime.irreducible.isRelPrime_iff_not_dvd.mpr
 exact fun he=>((g.full H hH).prime.irreducible.isRelPrime_iff_not_dvd.mp
  (g.disjoint H hH G hG hn)) (map_dvd _ he)
/-- The last partial of a square-free product is nonzero modulo every
active factor. This allows one auxiliary polynomial for all the factors. -/
theorem Group.partial(hH:H∈S):¬ toE H∣pderiv 3 (toE (prod18 S)):=by
 have h:=g.full H hH
 have hr:IsRelPrime (toE H) (toE (prod18 (S.erase H))):=by
  rw[prod18,map_prod]
  refine IsRelPrime.prod_right fun G hG=> ?_
  exact g.disjoint H hH G (mem_erase.mp hG).2 (mem_erase.mp hG).1.symm
 have he:prod18 S=H*prod18 (S.erase H):=(mul_prod_erase S id hH).symm
 rw[he,map_mul,pderiv_mul]
 intro hd
 have hx:=(dvd_add_left (dvd_mul_right (toE H) (pderiv 3 (toE (prod18 (S.erase H)))))).mp hd
 exact partial_out h.derivative (Ideal.mem_span_singleton.mpr (hr.dvd_of_dvd_mul_right hx))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}{xs:List Step}
/-- Apply one member's quote to the product of the left witness and ∂₃D. -/
theorem force_member{a w m e n:ℕ}{μ:I→ℕ}
  (pkt:Packet18 E ρ fam R env)(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H))
  (hd:H∣D)(hpartial:¬ toE H∣pderiv 3 (toE D))
  (hcount:n≤(hits fam jets H).card)
  (hp:Price D.totalDegree (Raw.index D) H.totalDegree (Raw.index H) n a w m)
  (ht:altitude 132145 D≤(D.totalDegree+Raw.index D)*178295)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) D (μ i))
  (hF:F∈physical k a w w 132145 (limitAt 132145 (altitude 132145 D) m e))
  (he:congruent (grid ρ) (word ρ fam) (fun i=>m-e*μ i) D F):H∣F:=by
 by_contra hnd
 have hf:F≠0:=fun hzero=>hnd (hzero ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 have hframe:toE D∈flat.frame E D.totalDegree (Raw.index D):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE D)∈flat.frame E (D.totalDegree-1) (Raw.index D-3):=
  flat.mem_frame.mpr ⟨(flat.mem_frame.mp hframe).1.pd 3,(flat.mem_frame.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 D
 have hmap:toE G=toE F*pderiv 3 (toE D):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (a+(D.totalDegree-1)) (w+(Raw.index D-3)):=by
  rw[hmap]
  exact flat.frame_mul (High18.mapped_frame hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hnd ((local_dvd hA.prime hA.degree_pos).mp h₁)
  exact hpartial h₂
 have hv:∀z∈hits fam jets H,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>read_zero.mpr ?_
  obtain⟨J,hc,hJ⟩:=chosen ρ fam hl
  have hvD:eval (jets z) (toE D)=0:=by
   obtain⟨P,hP⟩:=hd
   rw[hP,map_mul,map_mul,h.vanishes z hz,zero_mul]
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (pkt.fits z hl))
   hJ hc hμ he (read_zero.mp hvD) (mt read_zero.mpr h₁) halt
 apply(not_lt_of_ge (Nat.cast_le.mpr hcount:(n:ℚ)≤(hits fam jets H).card))
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.mid_intersection env.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤ m*178295:=
  (altitude_mono (by decide:132080≤132145) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 D≤(D.totalDegree+Raw.index D)*178295:=
  (altitude_mono (by decide:132080≤132145) D).trans ht
 have hpd:pderiv 3 D≠0:=by
  intro hz
  apply hpartial
  change toE H∣pderiv 3 (toE D)
  rw[pderiv_map,hz,map_zero]
  exact dvd_zero _
 have hGlt:altitude 132080 G≤(m+(D.totalDegree+Raw.index D))*178295:=by
  rw[show G=F*pderiv 3 D from rfl,altitude_mul hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((partial_height 3 hpd 132080).trans hHlt))
 have hs:ShortEq k (toE G):=by
  refine⟨G,_,_,⟨altitude_iff.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=flat_mem.mp hG
  rw[base_degree,base_index] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 have hboxH:PolyBox k 1100000000 (toE H):=by
  intro i
  obtain⟨p,hd,hp⟩:=pkt.box hA i
  exact⟨p,hd.trans (by decide),hp⟩
 exact(High18.solid_intersection h env hboxH hG hdegree hs hnot hv).trans_lt hp.sound
theorem prices_sound{B U a w m b u n:ℕ}
  (hp:prices s B U a w m=true)(hx:(b,u,n)∈s):Price B U b u n a w m:=by
 unfold prices at hp
 exact of_decide_eq_true (List.all_eq_true.mp hp (b,u,n) hx)
/-- Every left witness would be divisible by every member. -/
theorem left_reject{a w m e:ℕ}{μ:I→ℕ}
  (pkt:Packet18 E ρ fam R env)(g:Group ρ fam E R S s)
  (ht:altitude 132145 (prod18 S)≤((prod18 S).totalDegree+Raw.index (prod18 S))*178295)
  (hprices:prices s (prod18 S).totalDegree (Raw.index (prod18 S)) a w m=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) (prod18 S) (μ i))
  (hF:F∈physical k a w w 132145 (limitAt 132145 (altitude 132145 (prod18 S)) m e))
  (hn:¬prod18 S∣F)
  (he:congruent (grid ρ) (word ρ fam) (fun i=>m-e*μ i) (prod18 S) F):False:=by
 apply hn
 refine g.combine fun H hH=> ?_
 obtain⟨n,hside,hcount⟩:=g.counted H hH
 have hp:=prices_sound hprices hside
 have hdiv:H∣prod18 S:=dvd_prod_of_mem id hH
 exact force_member (D:=prod18 S) (H:=H) (e:=e) pkt (g.atom H hH) (g.full H hH) hdiv
  (g.partial hH) hcount hp ht hμ hF he
/-- Either row format suffices, since the left branch is impossible. -/
theorem residual(pkt:Packet18 E ρ fam R env)(g:Group ρ fam E R S s)
  (hc:test s (nac3 S) (nab6 S) A W xs=true):
  0<W∧A+nac3 S≤303∧W+nab6 S≤132 ∧
   ∃F,Residual ρ fam E (prod18 S) F A W:=by
 obtain⟨⟨hb,hu⟩,hq,hplan⟩:=test_sound hc
 obtain⟨hne,hd,hi,_⟩:=g.stats
 have ht:=g.height pkt hq
 have hl:=altitude_degree 132145 hne
 rw[hd] at hl
 have hrow:=hplan _ hl ht
 choose μ hμ hm using fun i=>product_precision g.nonempty g.atom (grid ρ i) (word ρ fam i)
 rw[←hd,←hi] at hrow ht
 have hm':∀i,μ i≤(prod18 S).totalDegree+Raw.index (prod18 S):=by
  rw[hd,hi]
  exact hm
 obtain⟨a,w,m,e,δ,hp,huse⟩:=hrow
 have reject:=fun (F:Form k)=>left_reject (e:=e) (F:=F) pkt g ht hp hμ
 rcases huse with ⟨hmet,hgain⟩ | ⟨c,r,p,q,y,hw,hr,hbnd,hmet,hgain⟩
 · obtain⟨F,hF,hn,he⟩:=hmet.pick_exact hμ hm' hgain
   exact(reject F hF hn he).elim
 rcases hmet.cover hm' hμ IRSProfile.card_index hgain with ⟨F,hF,hn,he⟩ | ⟨F,hF,h₀,hcontact⟩
 · exact(reject F hF hn he).elim
 exact⟨hw,hb,hu,F,assemble pkt.fits hne hr hbnd hμ hF h₀ hcontact⟩
theorem direct_reject(pkt:Packet18 E ρ fam R env)(g:Group ρ fam E R S s)
  (hc:test s (nac3 S) (nab6 S) A 0 xs=true):False:=
 (Nat.lt_irrefl 0) (residual pkt g hc).1
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {R H F G D : Form k} {S : Finset (Form k)} {s : Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {env : MidConcrete k fam (fieldJet E ρ fam)}
variable {A W : ℕ} {xs : List Step}
/-- Minimize the quotient for fixed D, without imposing a quota on D*F. -/
structure Tight (ρ₀ : K →+* k) (fam₀ : Family) (E₀ : Type) [Field E₀]
    [Algebra (Polynomial k) E₀] (D F : Form k) (A W : ℕ) : Prop
    extends Residual ρ₀ fam₀ E₀ D F A W where
  nz : D ≠ 0
  low : A+D.totalDegree ≤ 303
  thin : W+Raw.index D ≤ 132
  least : ∀ G, Residual ρ₀ fam₀ E₀ D G A W → F.totalDegree ≤ G.totalDegree
theorem Residual.minimize (h : Residual ρ fam E D F A W) (hd : D ≠ 0)
    (hb : A+D.totalDegree ≤ 303) (hu : W+Raw.index D ≤ 132) :
    ∃ G, Tight ρ fam E D G A W := by
  have hx : ∃ n, ∃ G, Residual ρ fam E D G A W ∧ G.totalDegree = n := ⟨_,F,h,rfl⟩
  obtain ⟨G,hg,he⟩ := Nat.find_spec hx
  refine ⟨G,hg,hd,hb,hu,fun P hp => ?_⟩
  rw [he]
  exact Nat.find_min' hx ⟨P,hp,rfl⟩
namespace Tight
variable (h : Tight ρ fam E D F A W)
include h
theorem launch : Launch18 ρ fam (D*F) E := by
  refine ⟨mul_ne_zero h.nz h.nonzero,?_,?_,h.height,h.hits⟩
  · rw [totalDegree_mul_of_isDomain h.nz h.nonzero,add_comm]
    exact (Nat.add_le_add_right h.degree _).trans h.low
  rw [index_mul h.nz h.nonzero,add_comm]
  exact (Nat.add_le_add_right h.width _).trans h.thin
theorem box (a : Atom F H) : PolyBox k (225*178295) (toE H) :=
  polyBox_map (altitude_iff.mp ((altitude_factors _ h.launch.ne
    (a.divides.trans (dvd_mul_left _ _))).trans h.height.le))
/-- Any cheaper replacement for H fails at a site outside the hit set of D. -/
theorem witness (a : Atom F H) (hg : G ≠ 0) (hb : G.totalDegree < H.totalDegree)
    (hu : Raw.index G ≤ Raw.index H) (ht : altitude 132145 G ≤ altitude 132145 H) :
    ∃ z ∈ sites fam jets D H,eval (jets z) (toE G) ≠ 0 := by
  obtain ⟨J,hJ⟩ := a.divides
  have h₀ := h.nonzero
  rw [hJ] at h₀
  have hj := right_ne_zero_of_mul h₀
  have hlt : (G*J).totalDegree < F.totalDegree := by
    rw [totalDegree_mul_of_isDomain hg hj,hJ,totalDegree_mul_of_isDomain a.prime.ne_zero hj]
    exact Nat.add_lt_add_right hb _
  by_contra! hx
  apply hlt.not_ge
  refine h.least _ ⟨mul_ne_zero hg hj,hlt.le.trans h.degree,?_,?_,?_⟩
  · apply le_trans _ h.width
    rw [index_mul hg hj,hJ,index_mul a.prime.ne_zero hj]
    exact Nat.add_le_add_right hu _
  · apply lt_of_le_of_lt _ h.height
    rw [altitude_mul h.nz (mul_ne_zero hg hj),hJ,altitude_mul h.nz h₀,altitude_mul hg hj,
      altitude_mul a.prime.ne_zero hj]
    exact Nat.add_le_add_left (Nat.add_le_add_right ht _) _
  intro z hz
  rw [map_mul,map_mul,mul_eq_zero]
  refine or_iff_not_imp_left.mpr fun hd => ?_
  have hv := h.on_complement hz hd
  rw [hJ,map_mul,map_mul,mul_eq_zero] at hv
  rw [map_mul,map_mul,mul_eq_zero]
  exact hv.imp_left (fun he => hx z (site_mem.mpr ⟨⟨hz,hd⟩,he⟩))
theorem outside (a : Atom F H) : IsRelPrime (toE H) (toE D) := by
  apply (a.typeCap (E:=E)).prime.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  obtain ⟨z,hz,_⟩ := h.witness (G:=1) a one_ne_zero (by simpa using a.degree_pos)
    (by simp [Raw.index,weightedTotalDegree,support_one,Finsupp.weight_apply])
    (by simp [Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply])
  rw [nc62 fam jets ((local_dvd a.prime a.degree_pos).mp hd)] at hz
  exact notMem_empty _ hz
theorem regular (a : Atom F H) (hi : 3 ∈ (toE H).vars) :
    ∃ z ∈ sites fam jets D H, eval (jets z) (pderiv 3 (toE H)) ≠ 0 := by
  have hdeg := (degree_factor h.nonzero a.divides).trans (h.degree.trans
    ((Nat.le_add_right _ _).trans h.low))
  have hd := active_partial ((base_degree (E:=E) H).le.trans_lt
    (hdeg.trans_lt (by decide : 303 < 2130706433))) hi
  have hd' := partial_degree 3 hd
  rw [pderiv_map] at hd hd'
  rw [base_degree,base_degree] at hd'
  have hn : pderiv 3 H ≠ 0 := fun hh => hd (by rw [hh,map_zero])
  have hw : WeightCap Fin.val (Raw.index H) (toE H) := cap_equiv.mp ((base_index (E:=E) H).le)
  rw [pderiv_map]
  refine h.witness a hn (by omega) ?_ ((Nat.le_add_right _ _).trans (partial_height 3 hn 132145))
  rw [←base_index (E:=E),←pderiv_map]
  exact cap_equiv.mpr ((hw.pd 3).mono (Nat.sub_le ..))
theorem rest_cover {T : Finset (Form k)} (p : Pack18 fam jets F T) :
    (Raw.rest fam jets D).card ≤ F.totalDegree + nat9 fam jets D T := by
  have hc := p.coverage (Raw.rest fam jets D) (filter_subset _ _)
  have he : locus jets (Raw.rest fam jets D) F = Raw.rest fam jets D :=
    filter_true_of_mem fun z hz => h.on_complement (mem_filter.mp hz).1 (mem_filter.mp hz).2
  rw [he] at hc
  exact hc
end Tight
/-- On the exceptional range, the common form of shape (303,132) has
a strictly lower intersection price than an exceptional hit count. -/
def CommonQuotes : Prop :=
  ∀ b u, nav4 b u → High18.Quote (117879^2) b u 303 132 (unit18*(3130*u)+1)
/-- Completeness is only needed for the final pricing of the rectangle. -/
def Covers (fam : Family) (y : K → Coord → E) (R D : Form k) : Prop :=
  ∀ H, Atom R H → 3 ∈ (toE H).vars → nav4 H.totalDegree (Raw.index H) →
    (∃ z ∈ hits fam y H, eval (y z) (pderiv 3 (toE H)) ≠ 0) →
    unit18*(3130*Raw.index H) < (hits fam y H).card → H ∣ D
theorem force_common (pkt : Packet18 E ρ fam R env) (q : CommonQuotes)
    (a : Atom F H) (hi : 3 ∈ (toE H).vars) (hw : nav4 H.totalDegree (Raw.index H))
    (hn : unit18*(3130*Raw.index H) < (hits fam jets H).card) : Atom R H := by
  have hs : H.totalDegree ≤ 251 :=
    hw.2.2.1.trans (by unfold na3k; split <;> decide)
  have h : Full fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H) :=
    ⟨⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hn),
      fun _ hz => (mem_filter.mp hz).2⟩,hi,hs⟩
  refine ⟨a.prime,?_,a.positive⟩
  by_contra he
  have hp := h.mid_intersection env.toMidSetup
    (High18.mapped_frame (full_box.mpr ⟨pkt.seed.low,pkt.seed.thin⟩))
    (fun hd => he ((local_dvd a.prime a.degree_pos).mp hd))
    (fun z hz => pkt.seed.vanishes z (h.inside hz))
  exact (hp.trans_lt (q _ _ hw).basic).not_ge (Nat.cast_le.mpr hn)
theorem Tight.opening (h : Tight ρ fam E D F A W) (pkt : Packet18 E ρ fam R env)
    (q : CommonQuotes) (hc : Covers fam jets R D) : naq7 fam jets F := by
  intro H a hi hw
  by_contra! hn
  obtain ⟨z,hz,hv⟩ := h.regular a hi
  have hd := hc H (force_common pkt q a hi hw hn) hi hw ⟨z,sites_subset _ _ _ _ hz,hv⟩ hn
  exact ((a.typeCap (E:=E)).prime.irreducible.isRelPrime_iff_not_dvd.mp
    (h.outside a)) (map_dvd _ hd)
theorem rectangle (pkt : Packet18 E ρ fam R env) (g : Group ρ fam E R S s)
    (hc : test s (nac3 S) (nab6 S) A W xs = true) :
    0<W ∧ ∃ F T, Tight ρ fam E (prod18 S) F A W ∧ Pack18 fam jets F T ∧
      nac3 T ≤ A ∧ nab6 T ≤ W ∧
      fam.labels.card ≤ F.totalDegree + (∑ H ∈ S,(hits fam jets H).card) +
        nat9 fam jets (prod18 S) T := by
  obtain ⟨hw,hb,hu,F,hF⟩ := residual pkt g hc
  obtain ⟨hn,hd,hi,_⟩ := g.stats
  obtain ⟨G,h⟩ := hF.minimize hn (by rw [hd]; exact hb) (by rw [hi]; exact hu)
  obtain ⟨T,p⟩ := nbn7 (fam:=fam) h.nonzero env.jets.values
  refine ⟨hw,G,T,h,p,p.degree.trans h.degree,p.order.trans h.width,?_⟩
  rw [←Raw.sum_rest fam jets (prod18 S)]
  exact (Nat.add_le_add (na52 fam jets S) (h.rest_cover p)).trans_eq (by omega)
/-- The numerical rectangle bound is an input. No enumeration is used here. -/
theorem reject_budget (pkt : Packet18 E ρ fam R env) (g : Group ρ fam E R S s)
    (hc : test s (nac3 S) (nab6 S) A W xs = true)
    (q : CommonQuotes) (hcov : Covers fam jets R (prod18 S))
    (budget : ∀ F T, Tight ρ fam E (prod18 S) F A W → Pack18 fam jets F T →
      naq7 fam jets F → nac3 T ≤ A → nab6 T ≤ W →
      (∑ H ∈ S,(hits fam jets H).card) + nat9 fam jets (prod18 S) T ≤ unit18*264939) :
    False := by
  obtain ⟨_,F,T,h,p,hb,hu,hl⟩ := rectangle pkt g hc
  have ht := budget F T h p (h.opening pkt q hcov) hb hu
  have hd := h.degree.trans ((Nat.le_add_right _ _).trans h.low)
  have hnum : unit18*264939 = 264939000000000000 := by decide
  rw [pkt.count] at hl
  omega
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {R H F G D : Form k} {S : Finset (Form k)} {s : Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {env : MidConcrete k fam (fieldJet E ρ fam)}
variable {A W : ℕ}
variable {y : K → Coord → E} {T : Finset (Form k)}
def Exceptional (fam : Family) (y : K → Coord → E) (R H : Form k) :=
  Atom R H ∧ 3 ∈ (toE H).vars ∧ nav4 H.totalDegree (Raw.index H) ∧
    (∃ z ∈ hits fam y H, eval (y z) (pderiv 3 (toE H)) ≠ 0) ∧
    unit18*(3130*Raw.index H) < (hits fam y H).card
structure Representatives (fam : Family) (y : K → Coord → E) (R : Form k)
    (S : Finset (Form k)) : Prop where
  member : ∀ H ∈ S, Exceptional fam y R H
  disjoint : ∀ H ∈ S, ∀ G ∈ S, H ≠ G → IsRelPrime (toE H) (toE G)
  covers : Covers fam y R (prod18 S)
/-- At each prime factor, either all eligible divisors were already covered
or one new representative suffices. No normalization choices are required. -/
theorem representatives (fam : Family) (y : K → Coord → E) (hR : R ≠ 0) :
    ∃ S, Representatives fam y R S := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hR rfl).elim
  | h₂ R hr =>
    exact ⟨∅,by simp,by simp,fun _ a => (a.prime.not_unit (isUnit_of_dvd_unit a.divides hr)).elim⟩
  | h₃ F H hf hp ih =>
    obtain ⟨S,e⟩ := ih hf
    have hmem (G) (hg : G ∈ S) : Exceptional fam y (H*F) G := by
      obtain ⟨a,hg⟩ := e.member G hg
      exact ⟨⟨a.prime,a.divides.trans (dvd_mul_left ..),a.positive⟩,hg⟩
    by_cases hc : Covers fam y (H*F) (prod18 S)
    · exact ⟨S,hmem,e.disjoint,hc⟩
    unfold Covers at hc
    push Not at hc
    obtain ⟨G,a,ha,hw,hreg,hn,hd⟩ := hc
    have hG : G ∣ H := (a.prime.dvd_or_dvd a.divides).resolve_right fun hv =>
      hd (e.covers G ⟨a.prime,hv,a.positive⟩ ha hw hreg hn)
    have hnew : G ∉ S := fun hg => hd (dvd_prod_of_mem id hg)
    have hrel (J) (hj : J ∈ S) : IsRelPrime (toE G) (toE J) := by
      apply (a.typeCap (E:=E)).prime.irreducible.isRelPrime_iff_not_dvd.mpr
      exact fun h => hd (((local_dvd a.prime a.degree_pos).mp h).trans (dvd_prod_of_mem id hj))
    refine ⟨insert G S,?_,?_,?_⟩
    · intro J hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨a,ha,hw,hreg,hn⟩
      exact hmem _ hj
    · intro J hj P hp' hne
      rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hp' with rfl|hp''
      · exact (hne rfl).elim
      · exact hrel _ hp''
      · exact (hrel _ hj').symm
      exact e.disjoint _ hj' _ hp'' hne
    intro J b hi hw' hr ht
    rw [prod18,prod_insert hnew]
    rcases b.prime.dvd_or_dvd b.divides with hj|hj
    · exact (hj.trans (a.prime.irreducible.dvd_symm hp.irreducible hG)).trans (dvd_mul_right ..)
    exact (e.covers J ⟨b.prime,hj,b.positive⟩ hi hw' hr ht).trans (dvd_mul_left ..)
/-- A subproduct can use its own list of possible member shapes. -/
theorem Representatives.group (r : Representatives fam jets R S)
    (ht : T ⊆ S) (hne : T.Nonempty)
    (hs : ∀ H ∈ T, (H.totalDegree,Raw.index H,unit18*(3130*Raw.index H)+1) ∈ s) :
    Group ρ fam E R T s := by
  refine ⟨hne,fun H hH => (r.member H (ht hH)).1,
    fun H hH G hG => r.disjoint H (ht hH) G (ht hG),?_,?_⟩
  · intro H hH
    obtain ⟨a,hi,hw,_,hn⟩ := r.member H (ht hH)
    exact ⟨⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hn),
      fun _ hz => (mem_filter.mp hz).2⟩,hi,hw.2.2.1.trans (by unfold na3k; split <;> decide)⟩
  exact fun H hH => ⟨_,hs H hH,(r.member H (ht hH)).2.2.2.2⟩
theorem Representatives.single (r : Representatives fam jets R S) (hH : H ∈ S) :
    Group ρ fam E R {H} [(H.totalDegree,Raw.index H,unit18*(3130*Raw.index H)+1)] :=
  r.group (singleton_subset_iff.mpr hH) (singleton_nonempty _) (by simp)
theorem opening_or_representatives (h : Minimal18 E ρ fam R env) :
    naq7 fam jets R ∨ ∃ S, S.Nonempty ∧ Representatives fam jets R S := by
  obtain ⟨S,r⟩ := representatives fam jets h.seed.ne
  rcases S.eq_empty_or_nonempty with he|hne
  · subst S
    left
    intro H a hi hw
    by_contra! hn
    have hd := r.covers H a hi hw (h.regular a hi) hn
    rw [prod18,prod_empty] at hd
    exact a.prime.not_unit (isUnit_of_dvd_one hd)
  exact .inr ⟨S,hne,r⟩
theorem Representatives.prior {z : ℕ} (r : Representatives fam jets R S)
    (pkt : Packet18 E ρ fam R env) (ht : T ⊆ S)
    (price : ∀ H ∈ T, nan6 H.totalDegree (Raw.index H) z ≤ 3130*Raw.index H) :
    Prior (toE (prod18 T)) fam.labels jets 144500 63000 (nac3 T) (nab6 T) z := by
  rw [prod18,map_prod,nac3,nab6]
  refine Prior.nb06 (fun H hH => ?_) (fun H hH G hG => r.disjoint H (ht hH) G (ht hG))
  obtain ⟨a,hi,hw,_,hn⟩ := r.member H (ht hH)
  exact pkt.prior a ⟨hi,hw.2.2.1.trans (by unfold na3k; split <;> decide),
    (Nat.mul_le_mul_left unit18 (price H hH)).trans_lt hn⟩
theorem limit231 {b u : ℕ} (g : MidSetup fam y)
    (hp : Prior (toE D) fam.labels y 144500 63000 b u 231) (hu : u ≤ 3*b) :
    u ≤ 24 := by
  by_contra! h
  have hx : nat4 9 25 231 := g.na0G
    (hp.narrow le_rfl le_rfl (by omega) (by omega) le_rfl) (by decide) (by decide)
  exact (by decide +kernel : ¬ nat4 9 25 231) hx
/-- All nonempty subproducts satisfy the 231-order capacity bound.
The bound can also be used after lowering either shape coordinate. -/
theorem Representatives.limit231 (r : Representatives fam jets R S)
    (pkt : Packet18 E ρ fam R env)
    (price : ∀ H ∈ S, nan6 H.totalDegree (Raw.index H) 231 ≤ 3130*Raw.index H)
    (ht : T ⊆ S) :
    nab6 T ≤ 24 ∧
    (∀ b u z : ℕ, 0 < b → b ≤ nac3 T → 0 < u → u ≤ nab6 T → 231 ≤ z → nat4 b u z) := by
  have hp := r.prior pkt ht (fun H hH => price H (ht hH))
  exact ⟨Window18.limit231 env.toMidSetup hp (naX5 T),
    fun _ _ _ hb hb' hu hu' hz => env.toMidSetup.na0G
      (hp.narrow le_rfl le_rfl hb' hu' hz) hb hu⟩
theorem Representatives.nc7l (r : Representatives fam jets R S)
    (pkt : Packet18 E ρ fam R env)
    (price : ∀ H ∈ S, nan6 H.totalDegree (Raw.index H) 231 ≤ 3130*Raw.index H)
    (ht : T ⊆ S) (hne : T.Nonempty) :
    nab6 T ≤ 24 ∧ nat4 (nac3 T) (nab6 T) 231 := by
  obtain ⟨hl,h⟩ := r.limit231 pkt price ht
  have hu := nc2W (fun H hH => (r.member H (ht hH)).1) hne
  have hb := naX5 T
  exact ⟨hl,h _ _ _ (by omega) le_rfl hu le_rfl le_rfl⟩
/-- A direct single-atom grid can also establish a stricter individual price. -/
theorem Representatives.direct {n : ℕ} {rows : List Biv.Step}
    (r : Representatives fam jets R S) (pkt : Packet18 E ρ fam R env) (hH : H ∈ S)
    (q : High18.Quote (117879^2) H.totalDegree (Raw.index H) 303 132 n)
    (hs : High18.schedule H.totalDegree (Raw.index H) n (132145*H.totalDegree) rows = true) :
    (hits fam jets H).card < n := by
  have g := r.single hH
  have a := (r.member H hH).1
  have hbox : PolyBox k 1100000000 (toE H) := by
    intro i
    obtain ⟨p,hd,hp⟩ := pkt.box a i
    exact ⟨p,hd.trans (by decide),hp⟩
  by_contra! hn
  exact (High18.upper a (g.full H (mem_singleton_self H)) env hbox pkt.fits hn q hs).not_ge
    (altitude_degree _ a.prime.ne_zero)
theorem Representatives.price231 (r : Representatives fam jets R S)
    (pkt : Packet18 E ρ fam R env) (q : CommonQuotes)
    (table : ∀ b u, nav4 b u → nan6 b u 231 ≤ 3130*u ∨
      ∃ rows, High18.schedule b u (unit18*(3130*u)+1) (132145*b) rows = true) :
    ∀ H ∈ S, nan6 H.totalDegree (Raw.index H) 231 ≤ 3130*Raw.index H := by
  intro H hH
  obtain ⟨_,_,hw,_,hn⟩ := r.member H hH
  rcases table _ _ hw with hp|⟨rows,hs⟩
  · exact hp
  exact ((r.direct pkt hH (q _ _ hw) hs).not_ge hn).elim
open Koala73.Slices Koala73.Slices.Orbit
theorem Tight.accessible (h : Tight ρ fam E D F A W) (a : Atom F H) (hi : 3 ∈ (toE H).vars) :
    Accessible (Ideal.span {toE H}) := by
  obtain ⟨z,hz,hz'⟩ := h.regular a hi
  have hp := (a.typeCap (E:=E)).prime
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨_,hp.ne_zero,rfl⟩,E,
    inferInstance,inferInstance,jets z,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  have he : MvPolynomial.map (algebraMap E E) (toE H) = toE H := by
    ext a
    rw [coeff_map]
    rfl
  rw [he]
  exact marked hp (site_mem.mp hz).2 hz'
/-- Combine D with a selected group from the quotient at any larger order.
Selection uses all hits, whereas the rectangle pays only for sites. -/
theorem Tight.join {T₀ : Finset (Form k)} {b u z : ℕ} (h : Tight ρ fam E D F A W)
    (env : MidConcrete k fam (fieldJet E ρ fam)) (p : Pack18 fam jets F T)
    (hp : Prior (toE D) fam.labels jets 144500 63000 b u 231)
    (hz : 231 ≤ z) (hs : T₀ ⊆ T) (hr : ∀ H ∈ T₀, Rich18 fam jets z H) :
    Prior (toE (D*prod18 T₀)) fam.labels jets 144500 63000 (b+nac3 T₀) (u+nab6 T₀) z := by
  rw [map_mul,prod18,map_prod,nac3,nab6]
  refine (hp.narrow le_rfl le_rfl le_rfl le_rfl hz).two (Prior.nb06 ?_
    (fun H hH G hG => p.disjoint H (hs hH) G (hs hG)))
    (IsRelPrime.prod_right (fun H hH => (h.outside (p.atom H (hs hH))).symm))
  intro H hH
  have a := p.atom H (hs hH)
  obtain ⟨hi,hw,hn⟩ := hr H hH
  have hf : Full fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H) :=
    ⟨⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hn),
      fun _ hx => (mem_filter.mp hx).2⟩,hi,hw⟩
  exact hf.nc5H env (h.box a) (by decide) hn
/-- A complete set of exceptional representatives is either directly excluded
or receives a quotient and a rectangle budget. The conclusion is exactly
the premise used by Minimal18.seal. -/
theorem opening_of_windows (h : Minimal18 E ρ fam R env) (q : CommonQuotes)
    (table : ∀ b u, nav4 b u → nan6 b u 231 ≤ 3130*u ∨
      ∃ rows, High18.schedule b u (unit18*(3130*u)+1) (132145*b) rows = true)
    (plan : ∀ S, S.Nonempty → Representatives fam jets R S →
      Prior (toE (prod18 S)) fam.labels jets 144500 63000 (nac3 S) (nab6 S) 231 →
      (∀ T ⊆ S, T.Nonempty → nab6 T ≤ 24 ∧ nat4 (nac3 T) (nab6 T) 231) →
      ∃ s A W xs, (∀ H ∈ S, (H.totalDegree,Raw.index H,unit18*(3130*Raw.index H)+1) ∈ s) ∧
        test s (nac3 S) (nab6 S) A W xs = true ∧
        (0 < W → ∀ F T, Tight ρ fam E (prod18 S) F A W → Pack18 fam jets F T →
          naq7 fam jets F → nac3 T ≤ A → nab6 T ≤ W →
          (∑ H ∈ S,(hits fam jets H).card) + nat9 fam jets (prod18 S) T ≤ unit18*264939)) :
    naq7 fam jets R := by
  rcases opening_or_representatives h with ho | ⟨S,hne,r⟩
  · exact ho
  have pkt := h.toPacket18
  have hp := r.price231 pkt q table
  obtain ⟨s,A,W,xs,hs,hc,hb⟩ := plan S hne r (r.prior pkt (Subset.refl S) hp)
    (fun _ => r.nc7l pkt hp)
  have g := r.group (Subset.refl S) hne hs
  by_cases hw : W = 0
  · subst W
    exact (direct_reject pkt g hc).elim
  exact (reject_budget pkt g hc q r.covers (hb (Nat.pos_of_ne_zero hw))).elim
end Aster71.Contact.Window18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
section
structure Base18(F:Form k):Prop where
 ne:F≠0
 low:F.totalDegree≤303
 thin:Raw.index F≤132
 head:altitude 132145 F<225*178295
structure Cap18(E:Type) [Field E] [Algebra (Polynomial k) E]
  (ρ:K →+* k)(fam:Family)(F:Form k)
  (g:MidConcrete k fam (fieldJet E ρ fam)):Prop where
 fits:Fits fam 132145
 seed:Base18 F
 accessible:∀{H},Atom F H→3∈(MvPolynomial.map (σ:=Fin 4)
  (algebraMap (Polynomial k) E) H).vars→ Accessible (Ideal.span
  {MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H})
 quota:(F.totalDegree≤97∧Raw.index F≤47)∨(MoreData (ρ:=ρ) g ∧
  ((F.totalDegree≤233∧Raw.index F≤103)∨MotionData (ρ:=ρ) g))
namespace Cap18
variable{g:MidConcrete k fam (fieldJet E ρ fam)}
theorem mini(h:Cap18 E ρ fam F g):
  Nonempty (Supply fam.labels (fieldJet E ρ fam) 540 235 540 (pocketRow k fam.labels (fieldJet E ρ fam) 540) Entry.pocketSum):=
 ⟨Entry.pocket_supply ρ fam (fun {z} hz=>h.fits z hz)⟩
theorem wide(h:Cap18 E ρ fam F g){b u s v:ℕ}(hb:b≤F.totalDegree)(hu:u≤Raw.index F)
  (hs:9280≤ s)(hv:199≤v)(hr:u=103→201≤v):
  naY8 k g.d (fieldJet E ρ fam) fam.labels b u s v:=by
 rcases h.quota with ⟨h₀,h₁⟩|⟨_,⟨h₀,h₁⟩|hm⟩
 · exact Or.inl ⟨by omega,by omega⟩
 · exact Or.inl ⟨by omega,by omega⟩
 obtain⟨X₁,Y₁,w,h₀,h₁,h₂,h₃,h₄⟩:=hm
 exact Or.inr ⟨X₁,Y₁,w,h₀,h₁,h₂,h₃,by omega,hv,h₄⟩
theorem paid(h:Cap18 E ρ fam F g){b u s v c:ℕ}(hb:b≤F.totalDegree)(hu:u≤Raw.index F)
  (he:(270≤c∧(v=62→275≤c)) ∨
   (48500≤c*(s/20)∧23500≤c*v∧(b≤97→u≤47→270≤c∧(v=62→275≤c)))):
  ∀B:Box (Fin 4),Pole.Budget B 120 (s/20) v c g.d (fieldJet E ρ fam) fam.labels:=by
 intro B
 rcases he with h'|⟨h₁,h₂,h₃⟩
 · exact Or.inl h'
 rcases h.quota with ⟨h₀,ha⟩ | ⟨⟨V,hV⟩,_⟩
 · exact Or.inl (h₃ (hb.trans h₀) (hu.trans ha))
 exact Or.inr ⟨h₁,47,by decide,h₂,V,hV⟩
end Cap18
end
section
local notation "Coord" => Fin 4
section
local notation "jets" => fieldJet E ρ fam
variable{H D:MvPolynomial Coord E}{T:Finset K}
 {b u n s r t z l v c m ε:ℕ}{bs:List ShiftBand18}
theorem Cap18.quote{env:MidConcrete k fam jets}(h:Cap18 E ρ fam F env)
  (hp:Prior D fam.labels jets 144500 63000 r t z)(hD:∀x∈T,eval (jets x) D≠0)
  (hX:Incidence fam jets H b u T)(hi:3∈H.vars)(ha:Accessible (Ideal.span {H}))
  (hb:b≤F.totalDegree)(hu:u≤Raw.index F)
  (hR:PolyBox k m H)(hm:m≤1100000000)
  (he:naV3 b u r t z n s v c ε bs):
  T.card≤unit18*n:=by
 have hn:0<unit18*n:=Nat.mul_pos Dp he.1
 have hb':=hb.trans h.seed.low
 have hu':=hu.trans h.seed.thin
 have hd:=active_partial (hX.degree.le.trans_lt (hb'.trans_lt (by decide:303<2130706433))) hi
 obtain⟨_,ht⟩:=he
 split at ht
 · obtain⟨hsmall,hs,hr⟩:=ht
   have hf:Full fam jets H b u T:=⟨hX,hi,hsmall⟩
   exact(hf.ndq0 env hp hD ha hR hm hn hs hr).le
 obtain⟨⟨hs,hlo,hhi,htight,hv,hc,haux,hm₀,hpo⟩,hr⟩:=ht
 have hpos:0<u:=lt_of_lt_of_le (by decide:0<3) (hX.mem_index hi)
 rw[na3j hX.degree_pos hpos] at haux
 have hx:(occupancy 540 235 b u r t z 540:ℚ)<Entry.pocketSum:=
  lt_of_le_of_lt (Nat.cast_le.mpr haux) (by norm_num[Entry.pocketSum])
 have hmode:naY8 k env.d jets fam.labels b u s v:=by
  rcases hm₀ with h₀|⟨h₀,h₁,h₂⟩
  · exact .inl h₀
  exact h.wide hb hu h₀ h₁ h₂
 obtain⟨mini⟩:=h.mini
 exact(nem9 env mini hp hD hX hi hb' hu' hd ha hR hm hx
  ⟨hs,hlo,hhi,htight,hv,hc⟩ (hmode.sub hX.inside)
  (fun B=>(h.paid (s:=s) (v:=v) (c:=c) hb hu hpo B).sub hX.inside) hn hr).le
end
section
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
 {S A:Finset (Form k)}{y:K→ Coord→E}
section
variable{v s m b u n r t c ε:ℕ}{bs:List ShiftBand18}{T:Finset K}
variable{D:Form k}{z:ℕ}
theorem Cap18.box(h:Cap18 E ρ fam F env)(a:Atom F H):
  PolyBox k (225*178295) (toE H):=
 polyBox_map (altitude_iff.mp ((altitude_factors _ h.seed.ne a.divides).trans h.seed.head.le))
theorem Cap18.prior(h:Cap18 E ρ fam F env)(a:Atom F H)
  (hr:Rich18 fam jets z H):
  Prior (toE H) fam.labels jets 144500 63000 H.totalDegree (Raw.index H) z:=by
 have hh:Full fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H):=
  ⟨⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hr.2.2),
  fun _ hx=>(mem_filter.mp hx).2⟩,hr.1,hr.2.1⟩
 exact hh.nc5H env (h.box a) Dp hr.2.2
theorem Cap18.tiny(h:Cap18 E ρ fam F env)(a:Atom F H)
  (i:Full fam jets (toE H) b u T)(hc:tiny18 b u n):T.card≤unit18*n:=by
 have hl:=i.low
 obtain⟨hb,hu,h₁,h₂⟩:=hc
 have hf:=(h.box a).mid_short Dp (i.degree.le.trans (by omega))
 let A:=(((unit18*n:ℕ):ℚ)-mid_discard b u)/571500000000000
 have ha:firstCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by unfold A;linarith only[h₁]
 have hq (hd:pderiv 2 (pderiv 3 (toE H))≠0) (hv:3≤u-2):
   secondCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by
  unfold A
  linarith only[h₂ (show u=5 by omega)]
 have ht:=i.mid_graph_count env hf
  (show u=u-2+2 by omega) (show graphSpeed b u≤19 by unfold graphSpeed;omega)
  (by omega) (by omega) (by unfold graphSpeed;omega) (le_max_right ..) ha hq
 exact(Nat.cast_le (α:=ℚ)).mp (ht.trans_eq (by unfold A;ring))
theorem Cap18.plane(h:Cap18 E ρ fam F env)(a:Atom F H)
  (i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) T)
  (hi:3∉(toE H).vars):
  T.card≤unit18*naO5 H.totalDegree (Raw.index H):=by
 have hb:=(degree_factor h.seed.ne a.divides).trans h.seed.low
 have hu:=(index_factor h.seed.ne a.divides).trans h.seed.thin
 have hpos:=a.positive
 have ht:=i.mid_projected env (h.box a) Dp a.positive hi
  (le_max_left H.totalDegree (Raw.index H+1)) (by omega) (by omega)
 exact Nat.cast_le.mp (ht.trans (naO5.sound ..))
theorem Cap18.pay(h:Cap18 E ρ fam F env)(a:Atom F H)
  (hp:Prior (toE D) fam.labels jets 144500 63000 r t z)(hi:3∈(toE H).vars)
  (he:na0B H.totalDegree (Raw.index H) r t z n):
  (sites fam jets D H).card≤unit18*n:=by
 rcases (sites fam jets D H).eq_empty_or_nonempty with hx|hx
 · simp[hx]
 have i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) (sites fam jets D H):=
  ⟨a.typeCap,fun _ hz=>(site_mem.mp hz).1.1,hx,fun _ hz=>(site_mem.mp hz).2⟩
 rcases he with he|⟨s,v,c,ε,bs,he⟩
 · exact h.tiny a ⟨i,hi,he.1.trans Dp⟩ he
 exact h.quote hp (fun _ hz=>(site_mem.mp hz).1.2) i hi (h.accessible a hi)
  (degree_factor h.seed.ne a.divides) (index_factor h.seed.ne a.divides)
  (h.box a) Dp he
end
section
variable{D:Form k}{b u n r t z w:ℕ}
namespace Cap18
variable(h:Cap18 E ρ fam F env)
include h
theorem routed(a:Atom F H)(hp:Prior (toE D) fam.labels jets 144500 63000 r t z)
  (ht:t≤3*r)(hi:3∈(toE H).vars)(he:na2s H.totalDegree (Raw.index H) t z n):
  (sites fam jets D H).card≤unit18*n:=by
 obtain⟨x,j,hx,hj,he⟩:=he
 exact(h.pay a (hp.narrow le_rfl le_rfl (by omega) hj le_rfl) hi he).trans
  (Nat.mul_le_mul_left _ hx)
theorem allHits(a:Atom F H)(hi:3∈(toE H).vars)(hw:naq7 fam jets F)
  (he:naU3 H.totalDegree (Raw.index H) n):(hits fam jets H).card≤unit18*n:=by
 rcases he with ⟨h₀,h₁⟩|ht
 · exact(hw H a hi h₀).trans (Nat.mul_le_mul_left _ h₁)
 have hp:Prior (toE 1) fam.labels jets 144500 63000 0 0 0:=by
  rw[map_one]
  exact Prior.none ..
 rw[←sites_one]
 exact h.routed a hp Dp hi ht
theorem paidRich(a:Atom F H)(hr:Rich18 fam jets 400 H)(hw:naq7 fam jets F)
  (price:red18):(hits fam jets H).card≤unit18*(3130*Raw.index H):=by
 have hp:=h.prior a hr
 have h₂:=index_le_degree H
 have h₃:3≤Raw.index H:=(a.typeCap (E:=E)).mem_index hr.1
 have he:=price H.totalDegree (Raw.index H) a.degree_pos hr.2.1 h₃
  (env.toMidSetup.na6R hp h₂) h₂ (fun d hd hd'=>env.toMidSetup.na0G
   (hp.narrow le_rfl le_rfl hd' le_rfl le_rfl) hd a.positive)
 have hx:=h.allHits a hr.1 hw he
 rcases le_total (3130*Raw.index H) (nan6 H.totalDegree (Raw.index H) 400) with hl|hl
 · rw[max_eq_right hl] at hx
   exact False.elim (hr.2.2.not_ge hx)
 rwa[max_eq_left hl] at hx
theorem paidOut(a:Atom F H)(hp:Prior (toE D) fam.labels jets 144500 63000 r t z)
  (ht:t≤3*r)(hw:naq7 fam jets F)
  (hf:¬ Rich18 fam jets 400 H)(hz:10≤Raw.index H→ ¬ Rich18 fam jets z H)
  (he:naL6 H.totalDegree (Raw.index H) t z n):
  (sites fam jets D H).card≤unit18*n:=by
 have hs:=card_le_card (sites_subset fam jets D H)
 by_cases hi:3∈(toE H).vars
 · have h₃:3≤Raw.index H:=(a.typeCap (E:=E)).mem_index hi
   rcases he.2 h₃ with h₀|h₀|⟨hb,h₀|⟨hu,h₀⟩⟩
   · exact hs.trans (h.allHits a hi hw h₀)
   · exact h.routed a hp ht hi h₀
   · refine hs.trans ((le_of_not_gt ?_).trans (Nat.mul_le_mul_left _ h₀))
     exact fun hm=>hf ⟨hi,hb,hm⟩
   refine hs.trans ((le_of_not_gt ?_).trans (Nat.mul_le_mul_left _ h₀))
   exact fun hm=>hz hu ⟨hi,hb,hm⟩
 have h₂:=nb05 hi
 rw[base_degree,base_index] at h₂
 rcases (hits fam jets H).eq_empty_or_nonempty with hx|hx
 · exact hs.trans (by simp[hx])
 have i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H):=
  ⟨a.typeCap,filter_subset _ _,hx,fun _ hz=>(mem_filter.mp hz).2⟩
 exact hs.trans ((h.plane a i hi).trans (Nat.mul_le_mul_left _ (he.1 h₂)))
end Cap18
end
end
end
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
variable{v w b u:ℕ}{xs:List Step}
def closes(b u A W v w:ℕ):Prop:=
 (A≤v∧W≤w)∨(v≤b+A∧w≤u+W)
def closesBoth(b u A W:ℕ):Prop:=
 closes b u A W 97 47∧closes b u A W 233 103
instance:Decidable (closesBoth b u A W):=by unfold closesBoth closes;infer_instance
theorem Group.adjust(g:Group ρ fam E R S s)(pkt:Packet18 E ρ fam R env)
  (ht:closes (nac3 S) (nab6 S) A W v w)
  (h₁:R.totalDegree≤v)(h₂:Raw.index R≤w)
  (hf:Residual ρ fam E (prod18 S) F A W):
  ∃J,Residual ρ fam E (prod18 S) J (min A v) (min W w):=by
 rcases ht with ⟨ha,hw⟩|⟨ha,hw⟩
 · rw[min_eq_left ha,min_eq_left hw]
   exact⟨F,hf⟩
 obtain⟨J,he⟩:=g.combine (F:=R) fun H hH=>(g.atom H hH).divides
 have n:=pkt.seed.ne
 rw[he] at n
 have nj:=right_ne_zero_of_mul n
 obtain⟨nz,hd,hu,_⟩:=g.stats
 rw[he,totalDegree_mul_of_isDomain nz nj,hd] at h₁
 rw[he,index_mul nz nj,hu] at h₂
 refine⟨J,nj,by omega,by omega,?_,?_⟩
 · rw[←he]
   exact pkt.seed.head
 rw[←he]
 exact pkt.seed.vanishes
def quota(env:MidConcrete k fam (fieldJet E ρ fam))(A W:ℕ):Prop:=
 (A≤97∧W≤47)∨(MoreData (ρ:=ρ) env ∧
  ((A≤233∧W≤103)∨MotionData (ρ:=ρ) env))
theorem Group.adjusted(g:Group ρ fam E R S s)(pkt:Packet18 E ρ fam R env)
  (ht:closesBoth (nac3 S) (nab6 S) A W)
  (hf:Residual ρ fam E (prod18 S) F A W):
  ∃a w J,a≤A∧w≤W∧quota (ρ:=ρ) env a w∧Residual ρ fam E (prod18 S) J a w:=by
 rcases pkt.quota with ⟨hb,hu⟩|⟨hp,⟨hb,hu⟩|hm⟩
 · obtain⟨J,hJ⟩:=g.adjust pkt ht.1 hb hu hf
   exact⟨_,_,J,min_le_left ..,min_le_left ..,.inl ⟨min_le_right ..,min_le_right ..⟩,hJ⟩
 · obtain⟨J,hJ⟩:=g.adjust pkt ht.2 hb hu hf
   exact⟨_,_,J,min_le_left ..,min_le_left ..,.inr ⟨hp,.inl ⟨min_le_right ..,min_le_right ..⟩⟩,hJ⟩
 exact⟨A,W,F,le_rfl,le_rfl,.inr ⟨hp,.inr hm⟩,hf⟩
theorem Tight.cap(h:Tight ρ fam E D F A W)(pkt:Packet18 E ρ fam R env)
  (hq:quota (ρ:=ρ) env A W):Cap18 E ρ fam F env:=by
 have t:=h.launch
 refine⟨pkt.fits,⟨h.nonzero,?_,?_,?_⟩,fun a=>h.accessible a,?_⟩
 · exact(degree_factor t.ne (dvd_mul_left ..)).trans t.low
 · exact(index_factor t.ne (dvd_mul_left ..)).trans t.thin
 · exact(altitude_factors _ t.ne (dvd_mul_left ..)).trans_lt t.head
 rcases hq with ⟨hb,hu⟩|⟨hp,⟨hb,hu⟩|hm⟩
 · exact .inl ⟨h.degree.trans hb,h.width.trans hu⟩
 · exact .inr ⟨hp,.inl ⟨h.degree.trans hb,h.width.trans hu⟩⟩
 exact .inr ⟨hp,.inr hm⟩
theorem affordable(pkt:Packet18 E ρ fam R env)(g:Group ρ fam E R S s)
  (ht:closesBoth (nac3 S) (nab6 S) A W)
  (hc:test s (nac3 S) (nab6 S) A W xs=true)
  (q:CommonQuotes)(hcov:Covers fam jets R (prod18 S))
  (budget:∀a w F T,Tight ρ fam E (prod18 S) F a w→ Pack18 fam jets F T →
   Cap18 E ρ fam F env→naq7 fam jets F→nac3 T≤A→nab6 T≤W →
   (∑H∈S,(hits fam jets H).card)+nat9 fam jets (prod18 S) T≤unit18*264939):
  False:=by
 obtain⟨_,hb,hu,F,hF⟩:=residual pkt g hc
 obtain⟨hn,hd,hi,_⟩:=g.stats
 obtain⟨a,w,J,ha,hw,hq,hJ⟩:=g.adjusted pkt ht hF
 obtain⟨G,h⟩:=hJ.minimize hn (by rw[hd];omega) (by rw[hi];omega)
 obtain⟨T,p⟩:=nbn7 (fam:=fam) h.nonzero env.jets.values
 have hn₀:=budget _ _ G T h p (h.cap pkt hq) (h.opening pkt q hcov)
  (p.degree.trans (h.degree.trans ha)) (p.order.trans (h.width.trans hw))
 have hr:=Nat.add_le_add (na52 fam jets S) (h.rest_cover p)
 rw[Raw.sum_rest fam jets (prod18 S),pkt.count] at hr
 have hl:=h.degree.trans ha
 have hm:unit18*264939=264939000000000000:=by decide
 omega
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
structure Policy where
 one:ℕ→ℕ→ℕ
 many:ℕ→ℕ→ℕ
def Policy.cap(p:Policy)(b u:ℕ):=max (p.one b u) (p.many b u)
def Policy.cut(p:Policy)(b u:ℕ):=max (3130*u) (p.one b u)
def Policy.pair(p:Policy)(b u c v:ℕ):=
 0<p.one c v∧c≤b∧v≤u∧0<p.cap (b-c) (u-v)
def Policy.arm(p:Policy)(c v z:ℕ):=
 if z=0 then p.one c v else min (p.one c v) (nan6 c v (z-1))
def due(b u:ℕ):(ℕ×ℕ×ℕ):=(b,u,unit18*(3130*u)+1)
abbrev Prices:=ℕ→ℕ→ℕ→ℕ→ℕ→ Prop
def Policy.allow(p:Policy)(b u z:ℕ)(x:Chart):Prop:=
 (z=0∨ ¬nat4 b u (z-1)) ∧
 ∀c v,p.pair b u c v→due c v∈x.sides ∧
  (0<x.w→3130*v<p.arm c v z →
   p.arm c v z+p.cap (b-c) (u-v)≤p.many b u)
def Offer(fee:Prices)(b u q:ℕ)(x:Chart):=
 x.b=b∧x.u=u∧(0<x.w→closesBoth b u x.a x.w∧fee b u x.a x.w q)
structure Record(p:Policy) (fee:Prices):Prop where
 bounds:∀b u,nav4 b u→Bound18 b u (p.cut b u)
 price:∀b u,nav4 b u→0<p.one b u→nan6 b u 231≤3130*u
 quote:CommonQuotes
 solo:∀b u,0<p.one b u→ ∃x:Chart,(∃ys,x.testify ys=true) ∧
  Offer fee b u (p.one b u) x∧due b u∈x.sides
 union:∀b u,u≤24→nat4 b u 231→(∃c v,p.pair b u c v) →
  ∃x:Chart,(∃ys,x.testify ys=true)∧Offer fee b u (p.many b u) x ∧
   ∃z,p.allow b u z x
variable{T:Finset (Form k)}{p:Policy}{fee:Prices}
def SumPrice(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)(fam:Family)
  (T:Finset (Form k))(q:ℕ):=
 0<q∧ ∑H∈T,(hits fam (fieldJet E ρ fam) H).card≤unit18*q
def Billed(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)(fam:Family)
  (p:Policy)(fee:Prices)(T:Finset (Form k)):Prop:=
 ∃(q:ℕ) (x:Chart),q≤p.cap (nac3 T) (nab6 T)∧SumPrice E ρ fam T q ∧
  Offer fee (nac3 T) (nab6 T) q x∧0<x.w∧(∃ys,x.testify ys=true) ∧
  ∀H∈T,due H.totalDegree (Raw.index H)∈x.sides
theorem Billed.pos(h:Billed E ρ fam p fee T):
  0<p.cap (nac3 T) (nab6 T):=by
 obtain⟨_,_,hl,hh,_⟩:=h
 exact hh.1.trans_le hl
theorem Billed.bound(h:Billed E ρ fam p fee T):
  ∑H∈T,(hits fam (fieldJet E ρ fam) H).card ≤
   unit18*p.cap (nac3 T) (nab6 T):=by
 obtain⟨_,_,hl,hh,_⟩:=h
 exact hh.2.trans (Nat.mul_le_mul_left _ hl)
variable[IsAlgClosed k]
theorem Representatives.upper_one(r:Representatives fam jets R S)(h:Record p fee)
  (pkt:Packet18 E ρ fam R env)(hH:H∈S):
  0<p.one H.totalDegree (Raw.index H) ∧
   (hits fam jets H).card≤unit18*p.one H.totalDegree (Raw.index H):=by
 obtain⟨a,hi,hw,_,hn⟩:=r.member _ hH
 have hg:=r.single hH
 have hup:(hits fam jets H).card≤unit18*p.cut H.totalDegree (Raw.index H):=by
  by_contra! hx
  exact h.bounds _ _ hw (H:=H) pkt ⟨a,hg.full H (mem_singleton_self _),hx⟩ rfl rfl
 unfold Policy.cut at hup
 rcases le_total (p.one H.totalDegree (Raw.index H)) (3130*Raw.index H) with hs|hs
 · rw[max_eq_left hs] at hup
   exact(hn.not_ge hup).elim
 rw[max_eq_right hs] at hup
 exact⟨lt_of_lt_of_le (Nat.mul_pos (by decide) a.positive) hs,hup⟩
theorem Representatives.goodLevel(r:Representatives fam jets R S)(h:Record p fee)
  (pkt:Packet18 E ρ fam R env):
  ∀H∈S,nan6 H.totalDegree (Raw.index H) 231≤3130*Raw.index H:=
 fun H hH=>h.price _ _ (r.member H hH).2.2.1 (r.upper_one h pkt hH).1
theorem Representatives.pickRate(r:Representatives fam jets R S)(h:Record p fee)
  (pkt:Packet18 E ρ fam R env)(ht:T⊆S)(hne:T.Nonempty){z:ℕ}
  (hh:z=0∨ ¬nat4 (nac3 T) (nab6 T) (z-1)):
  ∃H∈T,(hits fam jets H).card≤unit18*p.arm H.totalDegree (Raw.index H) z:=by
 rcases hh with hz|hz
 · obtain⟨H,hH⟩:=hne
   subst z
   exact⟨H,hH,(r.upper_one h pkt (ht hH)).2⟩
 by_contra! bad
 apply hz
 have hh:Prior (toE (prod18 T)) fam.labels jets 144500 63000
   (nac3 T) (nab6 T) (z-1):=by
  rw[prod18,map_prod,nac3,nab6]
  refine Prior.nb06 (fun H hH=>pkt.prior (r.member H (ht hH)).1 ?_)
   (fun H hH G hG=>r.disjoint H (ht hH) G (ht hG))
  obtain⟨a,hi,hw,_⟩:=r.member H (ht hH)
  have hu:=(r.upper_one h pkt (ht hH)).2
  have ht':=bad _ hH
  unfold Policy.arm at ht'
  refine⟨hi,hw.2.2.1.trans (by unfold na3k;split<;>decide),?_⟩
  split at ht'
  · exact(ht'.not_ge hu).elim
  rcases le_total (p.one H.totalDegree (Raw.index H))
    (nan6 H.totalDegree (Raw.index H) (z-1)) with hl|hl
  · rw[min_eq_left hl] at ht'
    exact(ht'.not_ge hu).elim
  rwa[min_eq_right hl] at ht'
 have hu:=nc2W (fun H hH=>(r.member H (ht hH)).1) hne
 have hb:=naX5 T
 exact env.toMidSetup.na0G hh (by omega) hu
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
variable[IsAlgClosed k]{p:Policy}{fee:Prices}{T:Finset (Form k)}
variable{x:Chart}
theorem Representatives.can(r:Representatives fam jets R S)
  (pkt:Packet18 E ρ fam R env)(ht:T⊆S)(hne:T.Nonempty)
  (hb:x.b=nac3 T)(hu:x.u=nab6 T)
  (hx:∃ys,x.testify ys=true)
  (ha:∀H∈T,due H.totalDegree (Raw.index H)∈x.sides):
  0<x.w:=by
 obtain⟨ys,hy⟩:=hx
 rw[Chart.testify,hb,hu] at hy
 exact(residual pkt (r.group ht hne ha) hy).1
theorem Representatives.billed(r:Representatives fam jets R S)(h:Record p fee)
  (pkt:Packet18 E ρ fam R env)(ht:T⊆S)(hne:T.Nonempty):
  Billed E ρ fam p fee T:=by
 induction T using Finset.strongInductionOn with
 | _ T ih=>
  by_cases hs:∃H,T={H}
  · obtain⟨H,rfl⟩:=hs
    obtain⟨hp,hH⟩:=r.upper_one h pkt (ht (mem_singleton_self H))
    obtain⟨x,hx,hh,hm⟩:=h.solo _ _ hp
    have hv:∀J∈({H}:Finset (Form k)),due J.totalDegree (Raw.index J)∈x.sides:=
     fun J hJ=>(mem_singleton.mp hJ).symm ▸ hm
    have hd:nac3 ({H}:Finset (Form k))=H.totalDegree:=by simp[nac3]
    have hi:nab6 ({H}:Finset (Form k))=Raw.index H:=by simp[nab6]
    have hb:=hh.1.trans hd.symm
    have hu:=hh.2.1.trans hi.symm
    have ha:=r.can pkt ht hne hb hu hx hv
    refine⟨p.one H.totalDegree (Raw.index H),x,?_,⟨hp,?_⟩,?_,ha,hx,hv⟩
    · rw[hd,hi]
      exact le_max_left ..
    · simpa only[sum_singleton] using hH
    rwa[hd,hi]
  have cut (H) (hH:H∈T):Billed E ρ fam p fee (T.erase H):=by
   apply ih _ (erase_ssubset hH) ((erase_subset _ _).trans ht)
   by_contra! h0
   apply hs
   exact⟨H,by rw[←insert_erase hH,h0];rfl⟩
  have eqn (H) (hH:H∈T):H.totalDegree+nac3 (T.erase H)=nac3 T ∧
    Raw.index H+nab6 (T.erase H)=nab6 T:=
   ⟨add_sum_erase _ totalDegree hH,add_sum_erase _ Raw.index hH⟩
  have pair (H) (hH:H∈T):
    p.pair (nac3 T) (nab6 T) H.totalDegree (Raw.index H):=by
   obtain⟨hd,hi⟩:=eqn H hH
   refine⟨(r.upper_one h pkt (ht hH)).1,by omega,by omega,?_⟩
   rw[←hd,←hi,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
   exact(cut H hH).pos
  obtain⟨hl,hv⟩:=r.nc7l pkt (r.goodLevel h pkt) ht hne
  obtain⟨J,hJ⟩:=show ∃J,J∈T from id hne
  obtain⟨x,hx,hf,z,hz,hb⟩:=h.union _ _ hl hv ⟨_,_,pair J hJ⟩
  have side (H) (hH:H∈T):=(hb _ _ (pair H hH)).1
  have h0:=r.can pkt ht hne hf.1 hf.2.1 hx side
  obtain⟨H,hH,hfee⟩:=r.pickRate h pkt ht hne hz
  have cost:3130*Raw.index H<p.arm H.totalDegree (Raw.index H) z:=by
   exact Nat.lt_of_mul_lt_mul_left (((r.member _ (ht hH)).2.2.2.2).trans_le hfee)
  have adj:=(hb _ _ (pair H hH)).2 h0 cost
  obtain⟨hd,hi⟩:=eqn H hH
  have hb₀:nac3 T-H.totalDegree=nac3 (T.erase H):=by omega
  have hu₀:nab6 T-Raw.index H=nab6 (T.erase H):=by omega
  rw[hb₀,hu₀] at adj
  refine⟨p.many (nac3 T) (nab6 T),x,le_max_right ..,⟨by omega,?_⟩,hf,h0,hx,side⟩
  rw[←add_sum_erase T _ hH]
  apply(Nat.add_le_add hfee (cut H hH).bound).trans
  rw[←Nat.mul_add]
  exact Nat.mul_le_mul_left _ adj
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
variable[IsAlgClosed k]{p:Policy}{fee:Prices}
def Complete:Prop:=
 ∀{k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  [IsAlgClosed k]{ρ:K →+* k}{fam:Family}{F:Form k}{g:MidConcrete k fam (fieldJet E ρ fam)},
  Minimal18 E ρ fam F g→naq7 fam (fieldJet E ρ fam) F
theorem Tight.split{V T:Finset (Form k)}(h:Tight ρ fam E D F A W)
  (p:Pack18 fam jets F T)(hs:V⊆T):
  (Raw.rest fam jets D).card≤F.totalDegree+(∑H∈V,(hits fam jets H).card)
   + nat9 fam jets (D*prod18 V) (T \ V):=by
 let J:=D*prod18 V
 have hc:=p.coverage (Raw.rest fam jets J) (filter_subset _ _)
 have he:locus jets (Raw.rest fam jets J) F=Raw.rest fam jets J:=by
  apply filter_true_of_mem
  intro z hz
  have hv:=(mem_filter.mp hz).2
  change eval (jets z) (toE J)≠0 at hv
  rw[show J=D*prod18 V from rfl,map_mul,map_mul] at hv
  exact h.on_complement (mem_filter.mp hz).1 (left_ne_zero_of_mul hv)
 rw[he] at hc
 change _≤F.totalDegree + ∑H∈T,(sites fam jets J H).card at hc
 have hh:(∑H∈V,(sites fam jets J H).card)=0:=by
  refine sum_eq_zero fun H hH=> ?_
  have hdv:H∣prod18 V:=Finset.dvd_prod_of_mem id hH
  rw[nc62 fam jets (hdv.trans (dvd_mul_left ..)),card_empty]
 have hx:=sum_sdiff hs (f:=fun H=>(sites fam jets J H).card)
 rw[hh,add_zero] at hx
 rw[←hx] at hc
 have hd:(hits fam jets J).card ≤
   (hits fam jets D).card + ∑H∈V,(hits fam jets H).card:=by
  apply le_trans _ (Nat.add_le_add_left (na52 fam jets V) _)
  unfold J hits
  rw[locus_mul]
  exact card_union_le ..
 have hb:=Raw.sum_rest fam jets J
 have hu:=Raw.sum_rest fam jets D
 change _≤_+nat9 fam jets J (T \ V) at hc
 change _≤_+nat9 fam jets J (T \ V)
 omega
variable{xs:List Step}
theorem affordableSplit(pkt:Packet18 E ρ fam R env)(g:Group ρ fam E R S s)
  (ht:closesBoth (nac3 S) (nab6 S) A W)
  (hc:test s (nac3 S) (nab6 S) A W xs=true)
  (q:CommonQuotes)(hcov:Covers fam jets R (prod18 S))
  (budget:∀a w F T,Tight ρ fam E (prod18 S) F a w→ Pack18 fam jets F T →
   Cap18 E ρ fam F env→naq7 fam jets F→nac3 T≤A→nab6 T≤W →
   (∑H∈S,(hits fam jets H).card)+(Raw.rest fam jets (prod18 S)).card≤unit18*264939+F.totalDegree):
  False:=by
 obtain⟨_,hb,hu,F,hF⟩:=residual pkt g hc
 obtain⟨hn,hd,hi,_⟩:=g.stats
 obtain⟨a,w,J,ha,hw,hq,hJ⟩:=g.adjusted pkt ht hF
 obtain⟨G,h⟩:=hJ.minimize hn (by rw[hd];omega) (by rw[hi];omega)
 obtain⟨T,p⟩:=nbn7 (fam:=fam) h.nonzero env.jets.values
 have hn₀:=budget _ _ G T h p (h.cap pkt hq) (h.opening pkt q hcov)
  (p.degree.trans (h.degree.trans ha)) (p.order.trans (h.width.trans hw))
 have hr:=Nat.add_le_add_right (na52 fam jets S) (Raw.rest fam jets (prod18 S)).card
 rw[Raw.sum_rest fam jets (prod18 S),pkt.count] at hr
 have hl:=h.degree.trans ha
 have hm:unit18*264939=264939000000000000:=by decide
 omega
def Breakdown(fee:Prices):Prop:=
 ∀{k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  [IsAlgClosed k]{ρ:K →+* k}{fam:Family}{R F:Form k}
  {S T:Finset (Form k)}{env:MidConcrete k fam (fieldJet E ρ fam)}
  {A W q a w:ℕ},S.Nonempty→Representatives fam (fieldJet E ρ fam) R S →
  Packet18 E ρ fam R env →
  Prior (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) (prod18 S))
   fam.labels (fieldJet E ρ fam) 144500 63000 (nac3 S) (nab6 S) 231 →
  fee (nac3 S) (nab6 S) A W q→Tight ρ fam E (prod18 S) F a w →
  Pack18 fam (fieldJet E ρ fam) F T→ Cap18 E ρ fam F env →
  naq7 fam (fieldJet E ρ fam) F→nac3 T≤A→nab6 T≤W →
  unit18*q+(Raw.rest fam (fieldJet E ρ fam) (prod18 S)).card≤unit18*264939+F.totalDegree
theorem folded(h:Record p fee)(g:Breakdown fee):Complete:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam R env hm
 rcases opening_or_representatives hm with ho | ⟨S,hne,r⟩
 · exact ho
 have pkt:=hm.toPacket18
 obtain⟨q,x,_,hp,ho,hx,⟨ys,hy⟩,ha⟩:=r.billed h pkt (Subset.refl S) hne
 have hs:=r.prior pkt (Subset.refl S) (r.goodLevel h pkt)
 obtain⟨hb,hu,hf⟩:=ho
 rw[Chart.testify,hb,hu] at hy
 have he:=hf hx
 exfalso
 refine affordableSplit pkt (r.group (Subset.refl S) hne ha) he.1 hy h.quote r.covers ?_
 intro a w F T ht hr hc hi h₀ h₁
 exact(Nat.add_le_add_right hp.2 _).trans (g hne r pkt hs he.2 ht hr hc hi h₀ h₁)
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Tests Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
variable{b u d n x m p:ℕ}
def thinCost(b u:ℕ):=(nan6 b u 400)
def thinRow(u:ℕ):ℕ→ℕ→ℕ→Bool
 | _,_,0=>true
 | x,p,n+1=>decide (naV3 x u 0 0 0 (thinCost x u) (originRate x u) 0 0 (p%100000000000) []) &&
  thinRow u (x+1) (p/100000000000) n
theorem thinRow.valid(he:thinRow u x p n)(hl:x≤b)(hh:b<x+n):
  naU3 b u (thinCost b u):=by
 induction n generalizing x p with
 | zero=>omega
 | succ n ih=>
  rw[thinRow,Bool.and_eq_true] at he
  rcases eq_or_lt_of_le hl with rfl|h
  · exact .inr ⟨_,0,le_rfl,le_rfl,.inr ⟨_,0,0,_,[],of_decide_eq_true he.1⟩⟩
  exact ih he.2 h (by omega)
def thinUpper(u:ℕ):Prop:=
 ∀b:ℕ,u≤3*b →
  (∀d:ℕ,0<d→d≤b→nat4 d u 400)→naU3 b u (thinCost b u)
theorem thinRow.limit(x p n:ℕ)(he:thinRow u x p n)(hd:3*x≤u+2)
  (hn:0<x+n)(top:¬ nat4 (x+n) u 400):thinUpper u:=by
 intro b hu hf
 apply valid he (by omega)
 exact lt_of_not_ge (fun h=>top (hf _ hn h))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
theorem nB5h:thinUpper 26:=
 thinRow.limit (u:=26) 9 254796843892503796019524804038102245916748242437733348624161402420239432474012372325703223501078448232771099782305083709522822192225225915813372235830390822122765063218845652432164412063321457858805212877286422111792650820947779642207777924182060779643120437622831202677772872009758480719927551388197573389321958745448819417221129192471462551907706035218906963123187368542591856656343018396430186182262843101805612544417885953218177155965061754556712817375181398172049515651703453490916864445092166939957831652370110616353388989 48 Kq Dp Dp Kq
theorem nB5i:thinUpper 27:=
 thinRow.limit (u:=27) 9 260713235752583220590025590878590253472801502510150122324853166312246023580202434900230924093021472238675181812368558338423503803894233218510352314005326622958081484227762645552259427293522412435907222304234732204856534521866531055216846507592150259350021320689895211386084782095668034220774573493205926195172041048587220228504652200463427471986433277619682141037195001006951931804459619135804970189537158351877144189618589317770184070074751822484624418042497381 42 Kq Dp Dp Kq
theorem nB5j:thinUpper 28:=
 thinRow.limit (u:=28) 10 2670592116026437775193262437324502604968011325855778668256617065912546762425425273370412250792667332488515206124691026137244968886942430273945524108578135239144044402372021806623526018700233318060162313757968022943339344227490846512255481522922360530694221662306492197191468221777582367215832332632138870340321194319180210000805532080565954320611219278204167592092022227876520027777352 35 Kq Dp Dp Kq
theorem nB5k:thinUpper 29:=
 thinRow.limit (u:=29) 10 2772668234727519998242273133020232710675134926900030171266932960232648670686926279945975260730126762586638213125659578502254527599322524608503525039235595248323700772462564744324418748674242118325722400489868923797946561235911357642338414583523177136171229702667412276321614222556144153223492111492214193359921934793777 29 Kq Dp Dp Kq
theorem nB5l:thinUpper 30:=
 thinRow.limit (u:=30) 10 295753824972934626062529117121979288877892382865861569528429246935282000367832797080772327741381642275121131932728282438027053336575268240053022659465205326365097659261356985512590627568425676649305254471768062521767856324987974204 21 Kq Dp Dp Kq
theorem nB5m:thinUpper 31:=
 thinRow.limit (u:=31) 11 301214587412987835898729635236744293919167072914874763428905379273286621609732841891719228175647272279323505272768885033727445497620 12 Kq Dp Dp Kq
theorem nB5n:thinUpper 32:=
 thinRow.limit (u:=32) 11 30561659833303040139403004651031329788975809 4 Kq Dp Dp Kq
theorem thinChecked(u:ℕ)(hl:26≤u)(hu:u≤32):thinUpper u:=by
 interval_cases u
 · exact nB5h
 · exact nB5i
 · exact nB5j
 · exact nB5k
 · exact nB5l
 · exact nB5m
 · exact nB5n
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Tests Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
variable{b u r t s z n d:ℕ}{V P₀ T:Finset (Form k)}
def Room(M:ℕ→ℕ)(z:ℕ):Prop:=
 ∀u,3≤u→u≤32→ ¬ nat4 (M u+1) u z
theorem Room.bound{M:ℕ→ℕ}(h:Room M z)
  (env:MidConcrete k fam jets)
  (hp:Prior (toE D) fam.labels jets 144500 63000 b u z)
  (hu:3≤u)(hu':u≤32):b≤M u:=by
 by_contra! hb
 exact h u hu hu' (env.toMidSetup.na0G
  (hp.narrow le_rfl le_rfl hb le_rfl le_rfl) (Nat.succ_pos _) (by omega))
def PriceCap(L:ℕ→ℕ→ℕ):Prop:=
 ∀b u r t,b≤r→ r≤113→3≤u→u≤25→u≤3*b→u≤t→t≤32 →
  min (3130*u) (nan6 b u 250)≤L r t*u
def firstLine(L:ℕ→ℕ→ℕ)(r t s:ℕ):=
 if r≤2∧t≤4 then 3000*t else 3130*s+L (r-(s+2)/3) (t-s)*(t-s)
def StepSize(t:ℕ):=t=0∨3≤t
theorem leg(hr:∀H∈V,Rich18 fam jets z H)(ha:∀H∈V,Atom F H):
  StepSize (nab6 V):=by
 rcases V.eq_empty_or_nonempty with he|he
 · exact .inl (by rw[he];simp[nab6])
 exact .inr (nc6K hr ha he)
theorem notWide(h:Cap18 E ρ fam F env)(a:Atom F H)
  (hr:Rich18 fam jets 400 H)(hw:naq7 fam jets F):Raw.index H≤25:=by
 by_contra! hl
 have hp:=h.prior a hr
 have he:=thinChecked (Raw.index H) hl (env.toMidSetup.na6R hp (index_le_degree H))
 have hn:=he H.totalDegree (index_le_degree H) (fun d hd hd'=>env.toMidSetup.na0G
  (hp.narrow le_rfl le_rfl hd' le_rfl le_rfl) hd a.positive)
 exact hr.2.2.not_ge (h.allHits a hr.1 hw hn)
theorem smallRates(b u:ℕ)(a:0<b)(c:b≤2)(d:3≤u)(e:u≤4)
  (f:u≤3*b):tiny18 b u (3000*u):=by
 interval_cases b<;>interval_cases u<;>first | omega | decide+kernel
theorem closePrice(h:Cap18 E ρ fam F env)(hw:naq7 fam jets F)
  (ha:∀H∈V,Atom F H)(hr:∀H∈V,Rich18 fam jets 400 H)
  (hb:nac3 V≤2)(hu:nab6 V≤4):
  (∑H∈V,(hits fam jets H).card)≤unit18*(3000*nab6 V):=by
 rw[nab6,mul_sum,mul_sum]
 refine sum_le_sum fun H hH=> ?_
 have a:=ha H hH
 have hi:=hr H hH
 have h₃:=(a.typeCap (E:=E)).mem_index hi.1
 have h₀:H.totalDegree≤nac3 V:=
  single_le_sum (f:=totalDegree) (fun _ _=>Nat.zero_le _) hH
 have h₁:=a.degree_pos
 have h₂:=index_le_degree H
 have h₄:Raw.index H≤nab6 V:=
  single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH
 have hc:naU3 H.totalDegree (Raw.index H) (3000*Raw.index H):=by
  refine .inr ⟨_,0,le_rfl,le_rfl,.inl ?_⟩
  exact smallRates _ _ h₁ (h₀.trans hb) h₃ (h₄.trans hu) h₂
 exact h.allHits a hi.1 hw hc
variable{L:ℕ→ℕ→ℕ}
theorem chargeFirst(h:Cap18 E ρ fam F env)(hw:naq7 fam jets F)
  (ha:∀H∈V,Atom F H)(hr:∀H∈V,Rich18 fam jets 400 H)
  (hL:PriceCap L)(hV:nac3 V≤113)(hu:nab6 V≤32)
  (hs:P₀⊆V)(hy:∀H∈V \ P₀, ¬Rich18 fam jets 250 H):
  (∑H∈V,(hits fam jets H).card) ≤
   unit18*firstLine L (nac3 V) (nab6 V) (nab6 P₀):=by
 unfold firstLine
 split
 · rename_i he
   exact closePrice h hw ha hr he.1 he.2
 rw[←sum_sdiff hs,add_comm (∑H∈V \ P₀,(hits fam jets H).card),Nat.mul_add]
 refine Nat.add_le_add ?_ ?_
 · rw[nab6,mul_sum,mul_sum]
   exact sum_le_sum fun H hH=>h.paidRich (ha H (hs hH)) (hr H (hs hH)) hw nc6J
 obtain⟨hd,hi⟩:=na2L hs
 have h₀:=naX5 P₀
 have h₁:nab6 V-nab6 P₀=nab6 (V \ P₀):=by omega
 rw[h₁]
 generalize eq:L _ _=n
 rw[nab6,mul_sum,mul_sum]
 refine sum_le_sum fun H hH=> ?_
 have hv:=(mem_sdiff.mp hH).1
 have a:=ha H hv
 have h₄:=hr H hv
 have h₃:=(a.typeCap (E:=E)).mem_index h₄.1
 have h₂:=notWide h a h₄ hw
 have h₅:H.totalDegree≤nac3 (V \ P₀):=
  single_le_sum (f:=totalDegree) (fun _ _=>Nat.zero_le _) hH
 have h₆:Raw.index H≤nab6 (V \ P₀):=
  single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH
 have h₇:(hits fam jets H).card≤unit18*nan6 H.totalDegree (Raw.index H) 250:=
  le_of_not_gt fun he=>hy H hH ⟨h₄.1,h₄.2.1,he⟩
 rw[←eq]
 refine le_trans ?_ (Nat.mul_le_mul_left unit18
  (hL H.totalDegree (Raw.index H) _ _ (by omega) (by omega) h₃ h₂
   (index_le_degree H) h₆ (by omega)))
 rcases le_total (3130*Raw.index H) (nan6 H.totalDegree (Raw.index H) 250) with hl|hl
 · rw[min_eq_left hl]
   exact h.paidRich a h₄ hw nc6J
 rwa[min_eq_right hl]
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
variable{u b c v i j q r t a w x z n:ℕ}{f:ℕ→Bool}
def everyN(f:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>f n && everyN f n
theorem everyN.atIdx(h:everyN f n)(hi:i<n):f i:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[everyN,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
  · exact h.1
  exact ih h.2 h'
def allN(a w:ℕ)(f:ℕ→Bool):=everyN (fun i=>f (i+a)) (w+1-a)
theorem allN.atIdx(h:allN a w f)(hi:a≤ i)(hi':i≤w):f i:=by
 have hh:=everyN.atIdx h (i:=i-a) (by omega)
 rwa[Nat.sub_add_cancel hi] at hh
def depth(x u:ℕ):=(x >>> (7*u))%128
def depthPass(x z:ℕ):=allN 3 32 fun u=>decide (¬ nat4 (depth x u+1) u z)
theorem depthPass.valid(h:depthPass x z):Room (depth x) z:=
 fun _ hl hu=>of_decide_eq_true (allN.atIdx h hl hu)
def slope(x b u:ℕ):=(x >>> (12*b+1368*u))%4096
def ratePass(x:ℕ)(b u:ℕ):=
 decide (slope x (b-1) u≤ slope x b u∧slope x b (u-1)≤ slope x b u ∧
  (3≤u→u≤25→u≤3*b →
   min (3130*u) (nan6 b u 250)≤ slope x b u*u))
def tierPass(x u:ℕ):=everyN (fun b=>ratePass x b u) 114
variable(h:∀u,u≤32→tierPass x u)
include h
theorem slope_guard(hb:b≤113)(hu:u≤32):
  slope x (b-1) u≤ slope x b u∧slope x b (u-1)≤ slope x b u ∧
  (3≤u→u≤25→u≤3*b →
   min (3130*u) (nan6 b u 250)≤ slope x b u*u):=
 of_decide_eq_true (everyN.atIdx (h u hu) (i:=b) (by omega))
theorem tierValid:PriceCap (slope x):=by
 intro b u r t hbr hr hu hu' he hut ht
 have hb:b≤113:=hbr.trans hr
 have md:slope x b u≤ slope x r u:=by
  induction r,hbr using Nat.le_induction with
  | base=>exact le_rfl
  | succ r _ ih=>exact(ih (by omega)).trans (slope_guard h hr (by omega:u≤32)).1
 have mi:slope x r u≤ slope x r t:=by
  induction t,hut using Nat.le_induction with
  | base=>exact le_rfl
  | succ t _ ih=>exact(ih (by omega)).trans (slope_guard h hr ht).2.1
 exact((slope_guard h hb (by omega:u≤32)).2.2 hu hu' he).trans
  (Nat.mul_le_mul_right _ (md.trans mi))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
variable{b u c v z q n m i j:ℕ}{p:Policy}{x:Chart}{fee:Prices}
structure Stripes where
 solo:ℕ
 both:ℕ
 start:ℕ
 total:ℕ
 levels:ℕ
def floorAt(x v:ℕ):=(x >>> (14*v))%128
def roofAt(x v:ℕ):=min 47 ((x >>> (14*v+7))%128)
def belongs(x c v:ℕ):=floorAt x v≤c∧c≤roofAt x v
instance (x c v:ℕ):Decidable (belongs x c v):=by unfold belongs;infer_instance
def Stripes.costs(d:Stripes):Policy:=
 ⟨fun b u=>if u≤17∧belongs d.solo b u∧belongs d.both b u
  then (d.start >>> (18*b+864*u))%262144 else 0,
  fun b u=>if u≤20∧belongs d.both b u
  then (d.total >>> (18*b+864*u))%262144 else 0⟩
def Stripes.stage(d:Stripes)(b u:ℕ):=
 50*((d.levels >>> (3*b+288*u))%8)
theorem Stripes.bound_one{d:Stripes}(h:0<d.costs.one c v):
  c≤47∧v≤17∧belongs d.solo c v∧belongs d.both c v:=by
 simp only[Stripes.costs] at h
 split at h
 · rename_i he
   exact⟨he.2.1.2.trans (min_le_left ..),he⟩
 omega
theorem Stripes.bound_cap{d:Stripes}(h:0<d.costs.cap c v):
  c≤47∧v≤20∧belongs d.both c v:=by
 rcases lt_max_iff.mp h with h|h
 · obtain⟨hc,hv,_,he⟩:=bound_one h
   exact⟨hc,by omega,he⟩
 simp only[Stripes.costs] at h
 split at h
 · rename_i he
   exact⟨he.2.2.trans (min_le_left ..),he⟩
 omega
variable{d:Stripes}{f:ℕ→ℕ→Bool}
instance:Decidable (p.pair b u c v):=by unfold Policy.pair;infer_instance
def allPairs(d:Stripes)(b u:ℕ)(f:ℕ→ℕ→Bool):=
 everyN (fun v=>
  let lo:=max (floorAt d.solo v) (b-roofAt d.both (u-v))
  let hi:=min (roofAt d.solo v) (b-floorAt d.both (u-v))
  allN lo hi (fun c=> !decide (d.costs.pair b u c v) || f c v)) (min u 17+1)
theorem allPairs.given(h:allPairs d b u f)(hp:d.costs.pair b u c v):f c v:=by
 obtain⟨_,hv,⟨h₁,h₂⟩,_⟩:=Stripes.bound_one hp.1
 obtain⟨_,_,h₃,h₄⟩:=Stripes.bound_cap hp.2.2.2
 have hc:=hp.2.1
 have hu:=hp.2.2.1
 have he:=everyN.atIdx h (i:=v) (by omega)
 have hh:=allN.atIdx he (i:=c) (by omega) (by omega)
 simpa only[decide_eq_true hp,Bool.not_true,Bool.false_or] using hh
def codeKey(b u:ℕ):=b+128*u
def panel{α:Type}(f:α→ℕ×ℕ):List α→ℕ
 | []=>0
 | c::cs=>(if (f c).1<128 then 1 <<< codeKey (f c).1 (f c).2 else 0) ||| panel f cs
theorem panel.lookup{α:Type}{sel:α→ℕ×ℕ}{xs:List α}
  (ha:b<128)(h:(panel sel xs).testBit (codeKey b u)):
  ∃x∈xs,sel x=(b,u):=by
 induction xs with
 | nil=>simp[panel] at h
 | cons x xs ih=>
  rw[panel,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with hx|hx
  · split at hx
    · rename_i hl
      rw[Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hx
      unfold codeKey at hx
      exact⟨x,List.mem_cons_self,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
    simp at hx
  obtain⟨y,hy,he⟩:=ih hx
  exact⟨y,List.mem_cons_of_mem _ hy,he⟩
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
variable{b u c v z q n m i j:ℕ}{p:Policy}{x:Chart}{fee:Prices}
 {d:Stripes}{xs ys:List Chart}
def axis(x:Chart):=(x.b,x.u)
def side(a:ℕ×ℕ×ℕ):=
 if a.2.2=unit18*(3130*a.2.1)+1 then (a.1,a.2.1) else (128,0)
def chosen(x:Chart)(b u:ℕ):=(panel side x.sides).testBit (codeKey b u)
theorem present(h:chosen x b u=true)(hb:b<128):due b u∈x.sides:=by
 obtain⟨⟨c,v,n⟩,he,hp⟩:=panel.lookup hb h
 unfold side at hp
 dsimp only at hp
 split at hp
 · rename_i hn
   obtain⟨rfl,rfl⟩:=Prod.mk.inj hp
   subst n
   exact he
 exact False.elim (by have:=(Prod.mk.inj hp).1;omega)
def permitted(p:Policy)(b u w z m c v:ℕ):Bool:=
 m.testBit (codeKey c v) &&
  decide (0<w→3130*v<p.arm c v z→p.arm c v z+p.cap (b-c) (u-v)≤p.many b u)
def admitChart(d:Stripes)(x:Chart):=
 let z:=d.stage x.b x.u
 decide (z=0∨ ¬nat4 x.b x.u (z-1)) &&
  allPairs d x.b x.u (permitted d.costs x.b x.u x.w z (panel side x.sides))
theorem admitChart.valid(h:admitChart d x):∃z,d.costs.allow x.b x.u z x:=by
 unfold admitChart at h
 rw[Bool.and_eq_true] at h
 refine⟨_,of_decide_eq_true h.1,?_⟩
 intro c v hp
 have hh:=allPairs.given h.2 hp
 rw[permitted,Bool.and_eq_true] at hh
 exact⟨present hh.1 ((Stripes.bound_one hp.1).1.trans_lt (by decide)),of_decide_eq_true hh.2⟩
abbrev Stubs:=List (ℕ×ℕ×ℕ×ℕ×ℕ)
variable{cs:Stubs}
def CoversFees(fee:Prices)(cs:Stubs):=
 ∀i∈cs,fee i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
def priceOK(cs:Stubs)(x:Chart)(n:ℕ):=
 decide (0<x.w→closesBoth x.b x.u x.a x.w∧(x.b,x.u,x.a,x.w,n)∈cs)
theorem priceOK.done(hs:CoversFees fee cs)(h:priceOK cs x n):Offer fee x.b x.u n x:=by
 refine⟨rfl,rfl,fun hw=> ?_⟩
 have hz:=(of_decide_eq_true h) hw
 exact⟨hz.1,hs _ hz.2⟩
def soloCheck(d:Stripes)(cs:Stubs)(x:Chart):=
 priceOK cs x (d.costs.one x.b x.u) && chosen x x.b x.u
def multiCheck(d:Stripes)(cs:Stubs)(x:Chart):=
 priceOK cs x (d.costs.many x.b x.u) && admitChart d x
def listed(xs:List Chart)(b u:ℕ):=(panel axis xs).testBit (codeKey b u)
theorem listed.find(hb:b≤94)(h:listed xs b u):
  ∃x∈xs,x.b=b∧x.u=u:=by
 obtain⟨x,hx,he⟩:=panel.lookup (show b<128 by omega) h
 exact⟨x,hx,Prod.mk.inj he⟩
def oneLine(d:Stripes)(m u:ℕ):=
 everyN (fun b=> !decide (0<d.costs.one b u) ||
  (m.testBit (codeKey b u) && decide (nan6 b u 231≤3130*u))) 48
def combination(d:Stripes)(m b u:ℕ):=
 m.testBit (codeKey b u) || !decide (nat4 b u 231) || allPairs d b u (fun _ _=>false)
def manyLine(d:Stripes)(m u:ℕ):=everyN (fun b=>combination d m b u) 95
theorem singleFind(h:∀u,u≤17→ oneLine d (panel axis xs) u)
  (hu:0<d.costs.one b u):
  listed xs b u∧nan6 b u 231≤3130*u:=by
 obtain⟨hb,h₁,_⟩:=Stripes.bound_one hu
 have he:=everyN.atIdx (h u h₁) (i:=b) (by omega)
 simpa only[decide_eq_true hu,Bool.not_true,Bool.false_or,Bool.and_eq_true,
  decide_eq_true_eq,listed] using he
theorem manyFind(h:∀u,u≤24→manyLine d (panel axis ys) u)
  (hu:u≤24)(ha:nat4 b u 231)(hp:d.costs.pair b u c v):
  b≤94∧listed ys b u:=by
 have h₀:=(Stripes.bound_one hp.1).1
 have h₁:=(Stripes.bound_cap hp.2.2.2).1
 have h₂:=hp.2.1
 have hb:b≤94:=by omega
 have hh:=everyN.atIdx (h u hu) (i:=b) (by omega)
 refine⟨hb,?_⟩
 rw[combination,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true ha,Bool.not_true] at hh
 rcases hh with (hh|hh)|hh
 · exact hh
 · contradiction
 have:false=true:=allPairs.given hh hp
 contradiction
def commonLine(u:ℕ):=
 everyN (fun b=>decide (nav4 b u →
  High18.Quote (117879^2) b u 303 132 (unit18*(3130*u)+1))) 64
theorem smallWedge(hw:nav4 b u):b≤63∧3≤u∧u≤19:=by
 obtain⟨ha,hb,hc,_⟩:=hw
 unfold na3k at hc
 split at hc<;>omega
theorem commonChecked(h:∀u,3≤u→u≤19→commonLine u):CommonQuotes:=by
 intro b u hw
 obtain⟨hb,hu,hv⟩:=smallWedge hw
 have he:=everyN.atIdx (h u hu hv) (i:=b) (by omega)
 exact of_decide_eq_true he hw
def CorrectRows(f:Chart→Bool)(xs:List Chart):=
 ∀x∈xs,f x=true
theorem auditRows{f:Chart→Bool}(h:xs.all f=true):CorrectRows f xs:=
 List.all_eq_true.mp h
theorem auditAppend{f:Chart→Bool}(h:CorrectRows f xs)(h':CorrectRows f ys):
  CorrectRows f (xs++ys):=
 fun x hm=>(List.mem_append.mp hm).elim (h x) (h' x)
theorem register(h:CoversFees fee cs)
  (h₀:Grid xs)(h₁:Grid ys)
  (h₂:∀u,u≤17→ oneLine d (panel axis xs) u)
  (h₃:∀u,u≤24→manyLine d (panel axis ys) u)
  (h₄:CorrectRows (soloCheck d cs) xs)(h₅:CorrectRows (multiCheck d cs) ys)
  (hc:CommonQuotes)(hb:∀b u,nav4 b u→Bound18 b u (d.costs.cut b u)):
  Record d.costs fee:=by
 refine⟨hb,fun _ _ _ ho=>(singleFind h₂ ho).2,hc,?_,?_⟩
 · intro b u ho
   have hl:=(Stripes.bound_one ho).1
   obtain⟨x,hx,rfl,rfl⟩:=listed.find (by omega:b≤94) (singleFind h₂ ho).1
   have ha:=h₄ x hx
   rw[soloCheck,Bool.and_eq_true] at ha
   exact⟨x,h₀ _ hx,priceOK.done h ha.1,present ha.2 (by omega)⟩
 intro b u hu ha hp
 obtain⟨c,v,hp⟩:=hp
 obtain⟨hl,he⟩:=manyFind h₃ hu ha hp
 obtain⟨x,hx,rfl,rfl⟩:=listed.find hl he
 have hf:=h₅ x hx
 rw[multiCheck,Bool.and_eq_true] at hf
 exact⟨x,h₁ _ hx,priceOK.done h hf.1,admitChart.valid hf.2⟩
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
variable{b u t s x y z i n m p d:ℕ}{alt:Bool}
def honor(alt:Bool)(t b u n:ℕ):=
 naL6 b u t 400 n∨alt=true∧na0x b u 4 30 n
theorem honor.extend(h:honor alt t b u n)(ht:t≤ s):
  honor alt s b u n:=
 h.imp_left (fun he=>other_more he ht le_rfl)
def stamp(b u t z n p:ℕ):Bool:=
 decide ((u≤2*b→naO5 b u≤n) ∧
  naV3 b u ((t+2)/3) t z n (p%32768) ((p >>> 15)%512)
   ((p >>> 24)%512) ((p >>> 33)%1099511627776) [])
theorem stamp.sound(h:stamp b u t z n p):na0x b u t z n:=by
 obtain⟨he,hh⟩:=of_decide_eq_true h
 exact⟨he,.inr ⟨n,t,le_rfl,le_rfl,.inr ⟨_,_,_,_,[],hh⟩⟩⟩
def sign(alt:Bool)(b u t n p:ℕ):=
 if alt && p%2 == 1 then stamp b u 4 30 n (p/2)
 else stamp b u t 400 n (p/2)
theorem signed(h:sign alt b u t n p):honor alt t b u n:=by
 unfold sign at h
 split at h
 · rename_i ha
   rw[Bool.and_eq_true] at ha
   exact .inr ⟨ha.1,stamp.sound h⟩
 obtain⟨h₀,h₁⟩:=stamp.sound h
 exact .inl ⟨h₀,fun _=>h₁.imp_right (fun hx=> .inl hx)⟩
def marksRow(alt:Bool)(t x u:ℕ):ℕ→ℕ→ℕ→Bool
 | _,_,0=>true
 | p,b,n+1=>sign alt b u t (Vector18.grid x b u) p &&
  marksRow alt t x u (p >>> 74) (b+1) n
theorem marksRow.sound(h:marksRow alt t x u p i n)(hb:i≤b)(hb':b< i+n):
  honor alt t b u (Vector18.grid x b u):=by
 induction n generalizing p i with
 | zero=>omega
 | succ n ih=>
  rw[marksRow,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hb with rfl|h'
  · exact signed h.1
  exact ih h.2 h' (by omega)
def BillRow(alt:Bool)(t x u:ℕ):Prop:=
 ∀b,u≤3*b→ b≤277→honor alt t b u (Vector18.grid x b u)
theorem marked(p:ℕ)
  (h:marksRow alt t x u p ((u+2)/3) (278-(u+2)/3)):
  BillRow alt t x u:=by
 intro b hu hb
 exact marksRow.sound h (by omega) (by omega)
def mutualRow(x y u:ℕ):=
 everyN (fun b=>decide (Vector18.grid y b u≤Vector18.grid x b u)) 278
structure Tall(alt:Bool) (t x:ℕ):Prop where
 checked:WideScan x
 pay:∀b u,0<b→0<u→u≤3*b→ b≤277→u≤121 →
  honor alt t b u (Vector18.grid x b u)
theorem Tall.book(h:WideScan x)(hl:Levy18 (Vector18.grid y) t 400 303 132)
  (hm:∀u,u≤67→mutualRow x y u=true)
  (hh:∀u,68≤u→u≤121→BillRow alt t x u):
  Tall alt t x:=by
 refine⟨h,?_⟩
 intro b u hb hu hw hd hi
 rcases le_or_gt u 67 with hv|hv
 · have eq:Vector18.grid y b u≤Vector18.grid x b u:=
    of_decide_eq_true (everyN.atIdx (hm u hv) (i:=b) (by omega))
   exact .inl (other_more (hl.pay _ _ hb hu hw (by omega) (by omega) hv) le_rfl eq)
 exact hh u hv hi b hw hd
end Aster71.Contact.Window18
end
end
