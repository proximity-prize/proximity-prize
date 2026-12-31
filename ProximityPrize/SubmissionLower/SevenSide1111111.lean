import ProximityPrize.SubmissionLower.SevenFlow4
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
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
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem sevenIter{F:Form k}{α β:k}(hr:Raw.index F≤0)
  (h:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-j)∣tube α β (iter 0 j F):=by
 induction j generalizing F m with
 | zero=>simpa only[iter_zero,Nat.sub_zero] using h
 | succ j ih=>
  have step:=partial_local 0 h
  rw[jet0,gone (i:=1) (lt_of_le_of_lt hr (by decide)),map_zero,add_zero] at step
  have hh:=ih (index_lo 0 hr) (cancel_line step)
  rw[Nat.sub_sub,Nat.add_comm 1] at hh
  rw[iter_next]
  exact hh

theorem maxPower{lhs rhs:Form k}{a b:ℕ}(h:lhs^a∣rhs)(h':lhs^b∣rhs):
  lhs^(max a b)∣rhs:=by
 rcases le_total a b with h₀|h₀
 · rwa[max_eq_right h₀]
 rwa[max_eq_left h₀]

theorem tinyBound{n:ℕ}(hn:n≤17)(f g:ℕ→ℕ)
  (ok:(List.range 18).all (fun j=>decide (f j≤g j))=true):f n≤g n:=
 of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_range.mpr (by omega)))

end Seven
end Triple
end
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD0000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))
local notation "PD00000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))
local notation "PD000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))
local notation "PD0000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))
local notation "PD00000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))))
local notation "PD000000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))))
local notation "PD0000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))
local notation "PD0011" t:max => (pd 0 (pd 0 (pd 1 (pd 1 t))))
local notation "PD001111111" t:max => (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 t)))))))))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PD1111" t:max => (pd 1 (pd 1 (pd 1 (pd 1 t))))
local notation "PD11111" t:max => (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 t)))))
local notation "PD1112" t:max => (pd 1 (pd 1 (pd 1 (pd 2 t))))
-- End of the local derivative notation.
theorem step3_1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (PD11 (PD11111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 3 2 2 ⟨0,7,0,0⟩
  [8519687] Kq

theorem step5_1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (PD11 (PD11111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 5 3 2 ⟨0,7,0,0⟩
  [60825606,8585223] Kq

theorem step7_1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (PD11 (PD11111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 7 4 2 ⟨0,7,0,0⟩
  [60891142,8650759,176162821,352329765,354485285] Kq

theorem step9_1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (PD11 (PD11111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 9 5 17 ⟨0,7,0,0⟩
  [528621574,71630855,2290099205,618660002,2204174341,4758511653,587400198,1617166374,3523223620,3670081667,1321207844,7342260324,6165823557,1176503395] Kq

theorem step11_1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 11-6)∣T (PD11 (PD11111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 11 6 10 ⟨0,7,0,0⟩
  [2644525061,499326982,58720449,42336263,1174408196,1761682437,1761746981,442762246,354746406,587210851,442500226,882974788,2642420772,4406183972,880805955] Kq

theorem step4_01111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (pd 0 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 4 3 8 ⟨1,7,0,0⟩
  [4325384] Kq

theorem step6_01111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 6 4 4 ⟨1,7,0,0⟩
  [18882567,4390920] Kq

theorem step8_01111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (pd 0 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 8 5 8 ⟨1,7,0,0⟩
  [69279751,12845064,117442566,234889254,237044774] Kq

theorem step10_01111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 10 6 40 ⟨1,7,0,0⟩
  [436346887,113573896,939533318,1059129350,2585862182,335741959,471859363,1512308775,1761615941,2642477188,704645157,4697817158,5287051365,589300836] Kq

theorem step12_01111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 12-7)∣T (pd 0 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 12 7 28 ⟨1,7,0,0⟩
  [1000357894,35856391,88473608,352324613,176160962,2348949542,824246435,556072999,1174413412,3525386309,880935044,2466260005,1763772453,293863494] Kq

theorem step5_001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (PD001111111 H):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 5 4 36 ⟨2,7,0,0⟩
  [4325385] Kq

theorem step7_001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (PD001111111 H):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 7 5 12 ⟨2,7,0,0⟩
  [14688264,4390921] Kq

theorem step9_001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD001111111 H):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 9 6 12 ⟨2,7,0,0⟩
  [39919624,8650761,50333703,100671527,102827047] Kq

theorem step11_001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 11-7)∣T (PD001111111 H):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 11 7 36 ⟨2,7,0,0⟩
  [251797512,71630857,304096263,151062535,505487399,694419496,178258084,704651334,352323622,880869509,1761804359,1763836006,706806854] Kq

theorem step13_001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 13-8)∣T (PD001111111 H):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 13 8 258 ⟨2,7,0,0⟩
  [4632625159,1197678600,646316041,1233128454,1233125571,15099633703,2997157928,5639307428,21141463110,10745816102,7046439013,7224756262,6165758085,881066055] Kq

theorem step6_0001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (pd 0 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 6 5 120 ⟨3,7,0,0⟩
  [4325386] Kq

theorem step8_0001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 8 6 60 ⟨3,7,0,0⟩
  [23076873,8585226] Kq

theorem step10_0001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 10 7 24 ⟨3,7,0,0⟩
  [35725321,8650762,37750792,75505704,77661224] Kq

theorem step12_0001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 12-8)∣T (pd 0 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 12 8 60 ⟨3,7,0,0⟩
  [209854473,88408074,253764616,125896712,379658280,736362537,503324743,178258085,1761804360,251660327,880869510,1763836007,505480263] Kq

theorem step14_0001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 14-9)∣T (pd 0 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 14 9 84 ⟨3,7,0,0⟩
  [945831944,484646921,176553994,201329671,3963756584,648347689,352321732,5286993991,1587609765,2113938471,1761615974,1361119271,1761738886] Kq

theorem step7_00001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (PD0000 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 7 6 330 ⟨4,7,0,0⟩
  [4325387] Kq

theorem step9_00001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD0000 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 9 7 330 ⟨4,7,0,0⟩
  [48242698,21168139] Kq

theorem step11_00001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 11-8)∣T (PD0000 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 11 8 66 ⟨4,7,0,0⟩
  [48308234,12845067,46139401,92282921,94438441] Kq

theorem step13_00001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 13-9)∣T (PD0000 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 13 9 990 ⟨4,7,0,0⟩
  [1937907722,1116012555,2308973577,1153501193,3231785001,8399355946,4152369224,19377881161,2076182568,1939865766,9688907911,19379912808,4154524744] Kq

theorem step15_00001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 15-10)∣T (PD0000 (PD11 (PD11111 H))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 15 10 4290 ⟨4,7,0,0⟩
  [35066494985,27454021642,7927627787,6228544520,180858527785,23255646250,17439916229,232534384712,9691201609,76818687016,47754315816,77512900774,77510746215,87199711367] Kq

theorem step8_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (PD000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 8 7 792 ⟨5,7,0,0⟩
  [4325388] Kq

theorem step10_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 10 8 132 ⟨5,7,0,0⟩
  [10493963,4390924] Kq

theorem step12_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 12-9)∣T (PD000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 12 9 264 ⟨5,7,0,0⟩
  [102834187,29622284,92276746,184557610,186713130] Kq

theorem step14_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 14-10)∣T (PD000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 14 10 198 ⟨5,7,0,0⟩
  [235020299,176488460,278930442,138479626,371269674,1235484715,461381705,2768437322,230688809,278921383,1384185992,2770468969,463537225] Kq

theorem step16_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 16-11)∣T (PD000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 16 11 2244 ⟨5,7,0,0⟩
  [15181299722,16209092619,3875930124,2306870281,93013024810,8810463275,116268277833,9691201610,32757523497,9688842438,19841222697,38755377256,42633068711,48444342408] Kq

theorem step9_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (PD0000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 9 8 1716 ⟨6,7,0,0⟩
  [4325389] Kq

theorem step11_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 11-9)∣T (PD0000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 11 9 1716 ⟨6,7,0,0⟩
  [56631308,29556749] Kq

theorem step13_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 13-10)∣T (PD0000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 13 10 1716 ⟨6,7,0,0⟩
  [383852556,117702669,327157771,654319659,656475179] Kq

theorem step15_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 15-11)∣T (PD0000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 15 11 1716 ⟨6,7,0,0⟩
  [1308762124,1233453069,1528833035,763430923,1965105195,8181252140,2399150154,17993760843,1199573034,1801453736,8996847753,17995792490,2401305674] Kq

theorem step17_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 17-12)∣T (PD0000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 17 12 7722 ⟨6,7,0,0⟩
  [49729781771,67723534348,13564772365,6597643274,353328308267,21594701868,431847710794,53983051851,106162037802,62979639338,143948521577,39585841351,172740378792,197929336969] Kq

theorem step10_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 10 9 3432 ⟨7,7,0,0⟩
  [4325390] Kq

theorem step12_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 12-10)∣T (PD00000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 12 10 1716 ⟨7,7,0,0⟩
  [31465485,16973838] Kq

theorem step14_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 14-11)∣T (PD00000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 14 11 3432 ⟨7,7,0,0⟩
  [471932941,151257102,381683724,763371564,765527084] Kq

theorem step16_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 16-12)∣T (PD00000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 16 12 5148 ⟨7,7,0,0⟩
  [2642550797,3045392398,3055559692,1526794252,3818987564,19380043821,4580188235,41985179724,2290092075,4200595625,20992557194,41987211371,4582343755] Kq

theorem step17_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 17-13)∣T (PD00000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 17 13 858 ⟨7,7,0,0⟩
  [763379724,530784269,126222350,383781899,1147151403,1145112619] Kq

theorem step11_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 11 10 6435 ⟨8,7,0,0⟩
  [4325391] Kq

theorem step13_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 13-11)∣T (PD000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 13 11 2145 ⟨8,7,0,0⟩
  [23076878,12779535] Kq

theorem step15_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 15-12)∣T (PD000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 15 12 429 ⟨8,7,0,0⟩
  [39919630,12845071,29362189,58728493,60884013] Kq

theorem step17_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 17-13)∣T (PD000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 17 13 6435 ⟨8,7,0,0⟩
  [2307006478,3183804431,2644517901,1321273357,3231785005,19610730542,3816824908,41985179725,1908410412,4200595626,20992557195,41987211372,3818980428] Kq

theorem step12_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD0000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 12 11 11440 ⟨9,7,0,0⟩
  [4325392] Kq

theorem step14_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD0000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 14 12 5720 ⟨9,7,0,0⟩
  [35659791,21168144] Kq

theorem step16_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD0000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 16 13 2288 ⟨9,7,0,0⟩
  [136388623,46399504,100665358,201334830,203490350] Kq

theorem step17_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD0000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 17 14 2288 ⟨9,7,0,0⟩
  [136454159,46465040,201335822,102828046] Kq

theorem step13_00000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 13 12 19448 ⟨10,7,0,0⟩
  [4325393] Kq

theorem step15_00000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD00000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 15 13 19448 ⟨10,7,0,0⟩
  [73408528,46333969] Kq

theorem step17_00000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00000000 (PD001111111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 17 14 19448 ⟨10,7,0,0⟩
  [786505744,277086225,570427407,1140858927,1143014447] Kq

theorem step17_1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(PD1111 (pd 3 H))=0)(h11122:(PD1112 (pd 2 H))=0)(h111112:(PD11 (PD1112 H))=0)
  (h:z^m∣T H):z^(min m 17-7)∣T (PD11 (PD11111 H)):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,5,1,0⟩] ⟨ht,hm,h1222,h11113,h11122,h111112,True.intro⟩ 17 7 20 ⟨0,7,0,0⟩
  [85983456,442769414,119603393,84344839,1763721252,880814084,704644257,2057374724,442507394,1761747973,1174408227,266667014,117833766,1763706978,440468610,1761616963] Kq


end Seven
end Triple
end
end Aster71.Contact
end
