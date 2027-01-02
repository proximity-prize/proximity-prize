import ProximityPrize.SubmissionLower.Substitute19
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
namespace aaa.CardCases19
theorem pick6 (a b c : ℕ) (h : a+2*b+3*c=6) (h₃ : c ≤ 1) :
    (a=0 ∧ b=3 ∧ c=0) ∨
    (a=1 ∧ b=1 ∧ c=1) ∨
    (a=2 ∧ b=2 ∧ c=0) ∨
    (a=3 ∧ b=0 ∧ c=1) ∨
    (a=4 ∧ b=1 ∧ c=0) ∨
    (a=6 ∧ b=0 ∧ c=0) := by
  have table : ∀ (a : Fin 7) (b : Fin 4) (c : Fin 2), a.val+2*b.val+3*c.val=6 →
    (a.val=0 ∧ b.val=3 ∧ c.val=0) ∨
    (a.val=1 ∧ b.val=1 ∧ c.val=1) ∨
    (a.val=2 ∧ b.val=2 ∧ c.val=0) ∨
    (a.val=3 ∧ b.val=0 ∧ c.val=1) ∨
    (a.val=4 ∧ b.val=1 ∧ c.val=0) ∨
    (a.val=6 ∧ b.val=0 ∧ c.val=0) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h

theorem pick7 (a b c : ℕ) (h : a+2*b+3*c=7) :
    (a=0 ∧ b=2 ∧ c=1) ∨
    (a=1 ∧ b=0 ∧ c=2) ∨
    (a=1 ∧ b=3 ∧ c=0) ∨
    (a=2 ∧ b=1 ∧ c=1) ∨
    (a=3 ∧ b=2 ∧ c=0) ∨
    (a=4 ∧ b=0 ∧ c=1) ∨
    (a=5 ∧ b=1 ∧ c=0) ∨
    (a=7 ∧ b=0 ∧ c=0) := by
  have table : ∀ (a : Fin 8) (b : Fin 4) (c : Fin 3), a.val+2*b.val+3*c.val=7 →
    (a.val=0 ∧ b.val=2 ∧ c.val=1) ∨
    (a.val=1 ∧ b.val=0 ∧ c.val=2) ∨
    (a.val=1 ∧ b.val=3 ∧ c.val=0) ∨
    (a.val=2 ∧ b.val=1 ∧ c.val=1) ∨
    (a.val=3 ∧ b.val=2 ∧ c.val=0) ∨
    (a.val=4 ∧ b.val=0 ∧ c.val=1) ∨
    (a.val=5 ∧ b.val=1 ∧ c.val=0) ∨
    (a.val=7 ∧ b.val=0 ∧ c.val=0) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h

end aaa.CardCases19
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace fZ2
set_option Elab.async false
variable (α β : k)
local notation "T" => aHn α β
local notation "z" => aGg α
private theorem f4Q (F : ahI k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem f4R (F : ahI k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem f4S (F : ahI k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem f4T (F : ahI k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem f4U (F : ahI k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem f4V (F : ahI k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem f3K (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 hi)))))) (by decide))
private theorem f3L (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 2 hi))))) (by decide))
private theorem f3M (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 2 (f4Z 2 hi)))) (by decide))
private theorem f3N (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem f3P (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem j61 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 3 hi)))) (by decide))
private theorem j62 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 2 (f4Z 3 hi))) (by decide))
private theorem j63 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 3 hi)) (by decide))

/- When the leading index-six monomials involve no zeroth coordinate,
the missing derivatives give an extra order of divisibility. -/
theorem j7L (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h0222 : (pd 0 (pd 2 (pd 2 (pd 2 H)))) = 0)
    (h0123 : (pd 0 (pd 1 (pd 2 (pd 3 H)))) = 0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨1,0,3,0⟩,⟨1,1,1,1⟩] ⟨ht,h0222,h0123,True.intro⟩ 10 4 24 ⟨0,2,2,0⟩
  [127942658,151069698,52431873,100802594,153289762,50340897,50399265,25428034,52502593,18882656,12714112] (by decide+kernel)

theorem j7K (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h0123 : (pd 0 (pd 1 (pd 2 (pd 3 H)))) = 0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨1,1,1,1⟩] ⟨ht,h0123,True.intro⟩ 10 4 6 ⟨0,3,0,1⟩
  [6496259,12599298,4457475,14754818,14689313,12650529,4202592,6358112] (by decide+kernel)

theorem j7J (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h000222 : (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0)
    (h000123 : (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) = 0)
    (h011112 : (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) = 0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨3,0,3,0⟩,⟨3,1,1,1⟩,⟨1,4,1,0⟩] ⟨ht,h000222,h000123,h011112,True.intro⟩ 10 5 2 ⟨0,6,0,0⟩
  [8716294,75636741,251667460,379652100,128188453,505487396,503448612,251660323,251854916,251666499,505480259,170000483,125894786,27263137] (by decide+kernel)

theorem j7G (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 72 ⟨0,2,2,0⟩
  [75579394,302006305,83959904,48431232,203433024,153231425,153296930,33557536,100795488,75825218] (by decide+kernel)

theorem j7D (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 48 ⟨1,0,3,0⟩
  [33628256,23265408,52438080,8391712,25298016] (by decide+kernel)

theorem j7F (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 36 ⟨0,3,0,1⟩
  [75579394,18948192,27533315,4391040,25175104,37758977,77734914,18877472,25494531] (by decide+kernel)

theorem j7C (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 216 ⟨1,1,1,1⟩
  [75513889,44114016,4391040,25175104,37758977,18877472,77669409,25298016] (by decide+kernel)

theorem j7E (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 1 ⟨0,6,0,0⟩
  [4194496,4587526,27328673,27590693,63045762,63176772,86179939] (by decide+kernel)

theorem j7B (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 20 ⟨1,4,1,0⟩
  [23085060,16982021,6291648,16842913,19202085,23199874,21233732] (by decide+kernel)

theorem j7A (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 120 ⟨2,2,2,0⟩
  [62930948,25370629,4194496,253894692,85991522,27328673,251732035,27590693,125960322,189005892,253952099] (by decide+kernel)

theorem j7x (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 160 ⟨3,0,3,0⟩
  [65028100,52633605,6291648,377626660,251666530,50397345,505487427,50659365,316801154,316932164,503513187] (by decide+kernel)

theorem j7z (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 120 ⟨2,3,0,1⟩
  [106971140,115548165,6291648,629284900,335552610,67174561,882974787,63177733,50659365,379715714,358875204,44043267,251667491,671285347,23069825,170066980] (by decide+kernel)

theorem j7w (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 6 720 ⟨3,1,1,1⟩
  [316686340,52633605,6291648,251732996,629284900,251666530,50397345,757145667,50659365,316801154,316932164,85986307,251667491,587399267,253953060] (by decide+kernel)

theorem j7y (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 14 ⟨2,6,0,0⟩
  [52568071,12910600,117449734,60884998] (by decide+kernel)

theorem j7v (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 140 ⟨3,4,1,0⟩
  [109191175,29687816,236987398,295960615,117508102,587399238,60817571,589430885,293666948] (by decide+kernel)

theorem j7u (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 1680 ⟨4,2,2,0⟩
  [304226311,166002696,939533318,237051942,1342439463,471926790,2938306630,469762211,3523346533,2057371780] (by decide+kernel)

theorem j7r (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 112 ⟨5,0,3,0⟩
  [75636743,21299208,237051942,212074535,176169029,587399238,60817571,648151141,293666948] (by decide+kernel)

theorem j7t (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 210 ⟨4,3,0,1⟩
  [14819335,8716296,88089606,119611430,63112199,107216935,88088645,119605254,293797958,31457443,295829605,146866308,88082469,90244165] (by decide+kernel)

theorem j7q (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 7 504 ⟨5,1,1,1⟩
  [52568071,10813448,119546886,293675046,105119783,178266181,146868230,295895110,29360291,293732453,148963460,178390054,90179621,176227397] (by decide+kernel)

theorem j7s (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 42 ⟨4,6,0,0⟩
  [10559497,4456458] (by decide+kernel)

theorem j7p (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 252 ⟨5,4,1,0⟩
  [10559497,8650762,37756968,27459625] (by decide+kernel)

theorem j7o (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 1008 ⟨6,2,2,0⟩
  [125902857,79953930,228597800,547553321,1057095752,706805863,176160902] (by decide+kernel)

theorem j7l (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 192 ⟨7,0,3,0⟩
  [52502537,73662474,75505704,419627049,794951752,604045415,178258054] (by decide+kernel)

theorem j7n (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 1008 ⟨6,3,0,1⟩
  [27336713,10747914,58852361,39847944] (by decide+kernel)

theorem j7k (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 8 1728 ⟨7,1,1,1⟩
  [86056969,38010890,151003176,176292873,295895081,75499528,792854600,706805863,176160902,606143528,301990983] (by decide+kernel)

theorem j7m (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 462 ⟨6,6,0,0⟩
  [4202507] (by decide+kernel)

theorem j7j (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 660 ⟨7,4,1,0⟩
  [4202507,6422571] (by decide+kernel)

theorem j7i (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 1980 ⟨8,2,2,0⟩
  [37756939,60948523,46202954] (by decide+kernel)

theorem j7g (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 440 ⟨9,0,3,0⟩
  [230694923,442630187,553713738,232783977] (by decide+kernel)

theorem j7h (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 990 ⟨8,3,0,1⟩
  [6299659,4260875] (by decide+kernel)

theorem j7f (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 9 1320 ⟨9,1,1,1⟩
  [44048395,33621003,29491243,48235562] (by decide+kernel)

end fZ2
end Triple
end

section

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace fZ2
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem j7H (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,ajj (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : bgm.bgp H≤1) (hb : H.totalDegree≤13)
    (hpv : bd5 H%2=0) (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤12 → x.degree%2=0 →
      ∀ i, aGg (pin i)^(min (μ i) 10-(10-(14-x.degree)/2)) ∣ aHn (pin i) (msg i) (cut x H)) :
    1834996 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : bd5 H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := j60 hv ((le_totalDegree hv).trans (show H.totalDegree≤16 by omega))
  have ad3 := hJp hn d
  have hs := j6Z hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have hvd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by omega
  have ht' : v 3≤1 := by
    rw [←bgm.aem]
    exact (Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (14-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    aIm.mp (j7M hs (drop v hq ht' hl hpv i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.af6 d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega
theorem j7I (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,ajj (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : bgm.bgp H≤1) (hb : H.totalDegree≤13)
    (hpv : bd5 H%2=0) (hd : 131071≤d) :
    1834996 ≤ (∑ i,(10-μ i)) + altitude d H := by
  apply j7H hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn he i
  have hz := j7N ht
  have hh := (hp i).divides
  rw [ad8] at hx
  rw [adW] at hn he ⊢
  unfold cut
  have cases := aaa.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact j7D _ _ hu.le hz hh
    · omega
    · exact j7x _ _ hu.le hz hh
    · omega
    · exact j7r _ _ hu.le hz hh
    · omega
    · exact j7l _ _ hu.le hz hh
    · omega
    · exact j7g _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact j7C _ _ hu.le hz hh
    · omega
    · exact j7w _ _ hu.le hz hh
    · omega
    · exact j7q _ _ hu.le hz hh
    · omega
    · exact j7k _ _ hu.le hz hh
    · omega
    · exact j7f _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact j7G _ _ hu.le hz hh
    · omega
    · exact j7A _ _ hu.le hz hh
    · omega
    · exact j7u _ _ hu.le hz hh
    · omega
    · exact j7o _ _ hu.le hz hh
    · omega
    · exact j7i _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact j7F _ _ hu.le hz hh
    · omega
    · exact j7z _ _ hu.le hz hh
    · omega
    · exact j7t _ _ hu.le hz hh
    · omega
    · exact j7n _ _ hu.le hz hh
    · omega
    · exact j7h _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · omega
    · exact j7B _ _ hu.le hz hh
    · omega
    · exact j7v _ _ hu.le hz hh
    · omega
    · exact j7p _ _ hu.le hz hh
    · omega
    · exact j7j _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact j7E _ _ hu.le hz hh
    · omega
    · exact j7y _ _ hu.le hz hh
    · omega
    · exact j7s _ _ hu.le hz hh
    · omega
    · exact j7m _ _ hu.le hz hh
end fZ2
end Triple
end
end aaa.adI
end
end SlopeRows
end
end
