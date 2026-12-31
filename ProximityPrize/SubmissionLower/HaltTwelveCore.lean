import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.Parity
set_option Elab.async false
set_option linter.all false
section
section
set_option linter.all false
section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open Aster71.Bevel

theorem slope_seven(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:7≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 by_cases hb8:8≤b
 · exact slope_four hi hc hp hb hu hs hb8 hr hm d hd
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 have hdeg:b-1≤x.degree:=by omega
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
  (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
end Triple
end Aster71.Contact
end
end TripleFour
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


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.spill_seven{χ L₀ L₁ y:ℕ}(τ:Trace ρ fam D S)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:7≤H.totalDegree)
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hg:χ%2=1→ ∃z∈fam.labels,eval (jets z) (toE H)≠0)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hs:topSlope H=L₁∨y≤L₀-L₁)
  (hlin:Raw.index H=6→H.totalDegree≤11→ Clipped.endWeight H≤1:=by omega):
  Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) y μ:=by
 refine⟨?_,by
  intro hχ hb₁
  have hu:Raw.index H=6:=by omega
  have ht:=hlin hu hb₁.le
  have hb':H.totalDegree≤16:=by omega
  have hd:131071≤131071+D.natDegree:=by omega
  by_cases he:Aster71.Contact.Triple.LineEight.summit H%2=0
  · have a:=Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
    have b:=Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
  have a:=Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
  have ho:Aster71.Contact.Triple.LineEight.summit H%2=1:=by omega
  have b:=Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
  simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
 intro M
 have hu:(if χ≤31 then 6 else 7)=Raw.index H:=by split<;>omega
 rw[Bevel.credit,if_pos (by omega:χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
 try dsimp only
 rw[hu,max_le_iff,max_le_iff,max_le_iff]
 have hv:∀n:ℕ,1≤n→n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
   H.totalDegree+n≤topSlope H:=by
  intro n hn hn'
  split at hn'<;>omega
 generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
 refine⟨?_,?_,?_,?_⟩
 · split
   next h=>
    obtain⟨h₆,h₁⟩:=h
    split_ifs with h₇ h₈ h₉
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    exact Nat.zero_le _
   exact Nat.zero_le _
 · split
   next ht=>
    obtain⟨z,hz,hz'⟩:=hg ht
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
     (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
     (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have:=τ.tight;omega)
    rw[Nat.mul_comm (H.totalDegree-1)]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _

end Aster71.Swell
end
end
end
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)

variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
section
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD00000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))
local notation "PD000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))
local notation "PD000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))))
local notation "PD00000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))
local notation "PD00000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))))
local notation "PD000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))
local notation "PD000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PL0" t:max => (partial_local 0 t)
local notation "PL00" t:max => (partial_local 0 (partial_local 0 t))
local notation "PL00000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t)))))
local notation "PL00001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t)))))
local notation "PL00003" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 t)))))
local notation "PL0001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t))))
local notation "PL1" t:max => (partial_local 1 t)
local notation "PL11" t:max => (partial_local 1 (partial_local 1 t))
local notation "PL111" t:max => (partial_local 1 (partial_local 1 (partial_local 1 t)))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(PD11 (PD11 (PD111 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112(hi:Raw.index H≤6):(PD11 (PD111 (pd 2 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122(hi:Raw.index H≤6):(PD111 (pd 2 (pd 2 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113(hi:Raw.index H≤6):(PD11 (PD11 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123(hi:Raw.index H≤6):(PD11 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem die223(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))

/- When the leading index-six monomials involve no zeroth coordinate,
the missing derivatives give an extra order of divisibility. -/
theorem pure10_1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h0222:(pd 0 (pd 2 (pd 2 (pd 2 H))))=0)
  (h0123:(pd 0 (pd 1 (pd 2 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (PD11 (pd 2 (pd 2 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨1,0,3,0⟩,⟨1,1,1,1⟩] ⟨ht,h0222,h0123,True.intro⟩ 10 4 24 ⟨0,2,2,0⟩
  [127942658,151069698,52431873,100802594,153289762,50340897,50399265,25428034,52502593,18882656,12714112] (by decide+kernel)

theorem pure10_1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h0123:(pd 0 (pd 1 (pd 2 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (PD111 (pd 3 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨1,1,1,1⟩] ⟨ht,h0123,True.intro⟩ 10 4 6 ⟨0,3,0,1⟩
  [6496259,12599298,4457475,14754818,14689313,12650529,4202592,6358112] (by decide+kernel)

theorem pure10_111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h000222:(PD000 (pd 2 (pd 2 (pd 2 H))))=0)
  (h000123:(PD000 (pd 1 (pd 2 (pd 3 H))))=0)
  (h011112:(pd 0 (PD11 (PD11 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (PD111 (PD111 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨3,0,3,0⟩,⟨3,1,1,1⟩,⟨1,4,1,0⟩] ⟨ht,h000222,h000123,h011112,True.intro⟩ 10 5 2 ⟨0,6,0,0⟩
  [8716294,75636741,251667460,379652100,128188453,505487396,503448612,251660323,251854916,251666499,505480259,170000483,125894786,27263137] (by decide+kernel)

theorem force10_1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (PD11 (pd 2 (pd 2 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 72 ⟨0,2,2,0⟩
  [75579394,302006305,83959904,48431232,203433024,153231425,153296930,33557536,100795488,75825218] (by decide+kernel)

theorem force10_0222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 0 (pd 2 (pd 2 (pd 2 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 48 ⟨1,0,3,0⟩
  [33628256,23265408,52438080,8391712,25298016] (by decide+kernel)

theorem force10_1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (PD111 (pd 3 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 36 ⟨0,3,0,1⟩
  [75579394,18948192,27533315,4391040,25175104,37758977,77734914,18877472,25494531] (by decide+kernel)

theorem force10_0123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 216 ⟨1,1,1,1⟩
  [75513889,44114016,4391040,25175104,37758977,18877472,77669409,25298016] (by decide+kernel)

theorem force10_111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD111 (PD111 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 1 ⟨0,6,0,0⟩
  [4194496,4587526,27328673,27590693,63045762,63176772,86179939] (by decide+kernel)

theorem force10_011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (PD11 (PD11 (pd 2 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 20 ⟨1,4,1,0⟩
  [23085060,16982021,6291648,16842913,19202085,23199874,21233732] (by decide+kernel)

theorem force10_001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00 (PD11 (pd 2 (pd 2 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 120 ⟨2,2,2,0⟩
  [62930948,25370629,4194496,253894692,85991522,27328673,251732035,27590693,125960322,189005892,253952099] (by decide+kernel)

theorem qforce10_000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD000 (pd 2 (pd 2 (pd 2 H)))):=
 sixEarned α β hi h [] True.intro 10 6 160 ⟨3,0,3,0⟩
  [65028100,52633605,6291648,377626660,251666530,50397345,505487427,50659365,316801154,316932164,503513187] (by decide+kernel)

theorem force10_000222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD000 (pd 2 (pd 2 (pd 2 H)))):=
 qforce10_000222 α β hi h

theorem force10_001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 120 ⟨2,3,0,1⟩
  [106971140,115548165,6291648,629284900,335552610,67174561,882974787,63177733,50659365,379715714,358875204,44043267,251667491,671285347,23069825,170066980] (by decide+kernel)

theorem force10_000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD000 (pd 1 (pd 2 (pd 3 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 720 ⟨3,1,1,1⟩
  [316686340,52633605,6291648,251732996,629284900,251666530,50397345,757145667,50659365,316801154,316932164,85986307,251667491,587399267,253953060] (by decide+kernel)

theorem force10_00111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD00 (PD111 (PD111 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 14 ⟨2,6,0,0⟩
  [52568071,12910600,117449734,60884998] (by decide+kernel)

theorem force10_00011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD000 (PD11 (PD11 (pd 2 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 140 ⟨3,4,1,0⟩
  [109191175,29687816,236987398,295960615,117508102,587399238,60817571,589430885,293666948] (by decide+kernel)

theorem force10_00001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD000011 (pd 2 (pd 2 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 1680 ⟨4,2,2,0⟩
  [304226311,166002696,939533318,237051942,1342439463,471926790,2938306630,469762211,3523346533,2057371780] (by decide+kernel)

theorem qforce10_00000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD00 (PD000 (pd 2 (pd 2 (pd 2 H))))):=
 sixEarned α β hi h [] True.intro 10 7 112 ⟨5,0,3,0⟩
  [75636743,21299208,237051942,212074535,176169029,587399238,60817571,648151141,293666948] (by decide+kernel)

theorem force10_00000222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD00 (PD000 (pd 2 (pd 2 (pd 2 H))))):=
 qforce10_00000222 α β hi h

theorem force10_00001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD0000 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 210 ⟨4,3,0,1⟩
  [14819335,8716296,88089606,119611430,63112199,107216935,88088645,119605254,293797958,31457443,295829605,146866308,88082469,90244165] (by decide+kernel)

theorem force10_00000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD000001 (pd 2 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 504 ⟨5,1,1,1⟩
  [52568071,10813448,119546886,293675046,105119783,178266181,146868230,295895110,29360291,293732453,148963460,178390054,90179621,176227397] (by decide+kernel)

theorem force10_0000111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000 (PD111 (PD111 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 42 ⟨4,6,0,0⟩
  [10559497,4456458] (by decide+kernel)

theorem force10_0000011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000001 (PD111 (pd 2 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 252 ⟨5,4,1,0⟩
  [10559497,8650762,37756968,27459625] (by decide+kernel)

theorem force10_0000001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000011 (pd 2 (pd 2 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 1008 ⟨6,2,2,0⟩
  [125902857,79953930,228597800,547553321,1057095752,706805863,176160902] (by decide+kernel)

theorem qforce10_0000000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000 (PD0000 (pd 2 (pd 2 (pd 2 H))))):=
 sixEarned α β hi h [] True.intro 10 8 192 ⟨7,0,3,0⟩
  [52502537,73662474,75505704,419627049,794951752,604045415,178258054] (by decide+kernel)

theorem force10_0000000222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000 (PD0000 (pd 2 (pd 2 (pd 2 H))))):=
 qforce10_0000000222 α β hi h

theorem force10_0000001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000000 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 1008 ⟨6,3,0,1⟩
  [27336713,10747914,58852361,39847944] (by decide+kernel)

theorem force10_0000000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000001 (pd 2 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 1728 ⟨7,1,1,1⟩
  [86056969,38010890,151003176,176292873,295895081,75499528,792854600,706805863,176160902,606143528,301990983] (by decide+kernel)

theorem force10_000000111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000 (PD111 (PD111 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 462 ⟨6,6,0,0⟩
  [4202507] (by decide+kernel)

theorem force10_000000011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000001 (PD111 (pd 2 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 660 ⟨7,4,1,0⟩
  [4202507,6422571] (by decide+kernel)

theorem force10_000000001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00 (PD00000011 (pd 2 (pd 2 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 1980 ⟨8,2,2,0⟩
  [37756939,60948523,46202954] (by decide+kernel)

theorem qforce10_000000000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000000 (pd 2 (pd 2 (pd 2 H)))):=
 sixEarned α β hi h [] True.intro 10 9 440 ⟨9,0,3,0⟩
  [230694923,442630187,553713738,232783977] (by decide+kernel)

theorem force10_000000000222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000000 (pd 2 (pd 2 (pd 2 H)))):=
 qforce10_000000000222 α β hi h

theorem force10_000000001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000000 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 990 ⟨8,3,0,1⟩
  [6299659,4260875] (by decide+kernel)

theorem force10_000000000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00 (PD00000001 (pd 2 (pd 3 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 1320 ⟨9,1,1,1⟩
  [44048395,33621003,29491243,48235562] (by decide+kernel)

end
end LineEight
end Triple
end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem plusBudget10(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hpv:summit H%2=0)(hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤12→x.degree%2=0 →
   ∀i,lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1834996≤(∑i,(10-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=cut_ne hv ((le_totalDegree hv).trans (show H.totalDegree≤16 by omega))
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 have hvd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(14-v.degree)/2
 let val:=fun i=>min (μ i) 10-(10-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' hl hpv i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 interval_cases v.degree<;>omega
theorem plusReserve10(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hpv:summit H%2=0)(hd:131071≤d):
  1834996≤(∑i,(10-μ i))+altitude d H:=by
 apply plusBudget10 hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn he i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact force10_0222 _ _ hu.le hz hh
   · omega
   · exact force10_000222 _ _ hu.le hz hh
   · omega
   · exact force10_00000222 _ _ hu.le hz hh
   · omega
   · exact force10_0000000222 _ _ hu.le hz hh
   · omega
   · exact force10_000000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact force10_0123 _ _ hu.le hz hh
   · omega
   · exact force10_000123 _ _ hu.le hz hh
   · omega
   · exact force10_00000123 _ _ hu.le hz hh
   · omega
   · exact force10_0000000123 _ _ hu.le hz hh
   · omega
   · exact force10_000000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force10_1122 _ _ hu.le hz hh
   · omega
   · exact force10_001122 _ _ hu.le hz hh
   · omega
   · exact force10_00001122 _ _ hu.le hz hh
   · omega
   · exact force10_0000001122 _ _ hu.le hz hh
   · omega
   · exact force10_000000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force10_1113 _ _ hu.le hz hh
   · omega
   · exact force10_001113 _ _ hu.le hz hh
   · omega
   · exact force10_00001113 _ _ hu.le hz hh
   · omega
   · exact force10_0000001113 _ _ hu.le hz hh
   · omega
   · exact force10_000000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · omega
   · exact force10_011112 _ _ hu.le hz hh
   · omega
   · exact force10_00011112 _ _ hu.le hz hh
   · omega
   · exact force10_0000011112 _ _ hu.le hz hh
   · omega
   · exact force10_000000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force10_111111 _ _ hu.le hz hh
   · omega
   · exact force10_00111111 _ _ hu.le hz hh
   · omega
   · exact force10_0000111111 _ _ hu.le hz hh
   · omega
   · exact force10_000000111111 _ _ hu.le hz hh
end LineEight
end Triple
end
end Aster71.Contact
end
end SlopeRows
end
