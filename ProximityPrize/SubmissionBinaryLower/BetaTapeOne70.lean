import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqfbf_0:_F:=(_p (_s (_n 1) _v5))
private abbrev _cqfbf_1:_F:=(_p (_s (_n 1) _v1))
private abbrev _cqfbf_2:_F:=(_p (_s (_s (_s (_m 2 _v8) _v0) _v4) _v5))
private abbrev _cqfbf_3:_F:=(_al (_bo (_p (_g _v3)) (_p (_g _v5))) (_bo (_p (_s _v3 (_n 1))) (_p (_s _v5 (_n 1)))))
private abbrev _cqfbf_4:_F:=(_p (_s _v0 _v1))
private abbrev _cqfbf_5:_F:=(_p (_g (_s (_s (_s (_m 2 _v8) _v0) _v4) _v5)))
private abbrev _cqfbf_6:_F:=(_p (_s _v3 (_m 2 _v11)))
private abbrev _cqfbf_7:_F:=(_p (_s (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (_m 2 _v10)))
private abbrev _cqfbf_8:_F:=(_p (_a (_s _v9 _v3) (_n 2)))
private abbrev _cqfbf_9:_F:=(_al (_p (_s (_n 3) _v3)) (_al (_p (_s _v3 (_n 5))) (_p (_s _v9 _v3))))
private abbrev _cqfbf_10:_F:=(_p (_a (_s _v1 _v0) (_m 2 _v12)))
private abbrev _cqfbf_11:_F:=(_p (_g (_a (_s _v1 _v0) (_m 2 _v12))))
private abbrev _cqfbf_12:_F:=(_p (_g (_s _v3 (_m 2 _v11))))
private abbrev _cqfbf_13:_F:=(_p (_a _v4 (_n 1)))
private abbrev _cqfbf_14:_F:=(_p (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)))
private abbrev _cqfbf_15:_F:=(_p (_s _v2 (_m 2 _v13)))
private abbrev _cqfbf_16:_F:=(_p (_a (_s (_n 1) _v2) (_m 2 _v13)))
private abbrev _cqfbf_17:_F:=(_p (_s _v8 (_m 2 _v14)))
private abbrev _cqfbf_18:_F:=(_p (_a (_s _v15 _v3) (_n 1)))
private abbrev _cqfbf_19:_F:=(_al (_p (_s (_n 7) _v3)) (_al (_p (_s _v3 (_n 9))) (_p (_s _v9 _v3))))
private abbrev _cqfbf_20:_F:=(_p (_s (_a _v16 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_m 2 _v10)))
private abbrev _cqfbf_21:_F:=(_p (_a _v16 (_n 1)))
private abbrev _cqfbf_22:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_g _v8) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v0) _v2) (_m 6 _v3))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v0) (_m 3 _v5)) (_m 4 _v2)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v8 (_m 4 _v3)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v8 (_m 4 _v3)) _v5) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 1))) (_al (_p (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_p (_s (_m 2 _v10) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))))))))))
private abbrev _cqfbf_23:_F:=(_p (_s (_a (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) _v8) (_m 2 _v17)))
private abbrev _cqfbf_24:_F:=(_p (_a (_s (_n 1) (_a (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) _v8)) (_m 2 _v17)))
private abbrev _cqfbf_25:_F:=(_p (_g (_s _v8 (_m 2 _v14))))
private abbrev _cqfbf_26:_F:=(_p (_a (_s (_n 1) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_m 2 _v10)))
private abbrev _cqfbf_27:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_g _v8) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v0) _v2) (_m 6 _v3))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v0) (_m 3 _v5)) (_m 4 _v2)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v8 (_m 4 _v3)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v8 (_m 4 _v3)) _v5) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 1))) (_al (_p (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_al (_p (_a (_a _v16 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_n 1))) (_p (_s (_a (_a (_m 2 _v16) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_n 2)) _v8))))))))))
private abbrev _cqfbf_28:_F:=(_p (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 12)))
private abbrev _cqfbf_29:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0)) (_p (_a (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v0)) (_m 4 _v4)) (_n 16)))))
private abbrev _cqfbf_30:_F:=(_p (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 8)))
private abbrev _cqfbf_31:_F:=(_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_p (_s _v15 _v3))))
private abbrev _cqfbf_32:_F:=(_al (_p (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 7))) (_bo (_p (_s (_s _v4 _v0) (_n 1))) (_p (_s _v3 (_n 1)))))
private abbrev _cqfbf_33:_F:=(_al (_p (_g _v3)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v4)) (_m 4 _v0)) (_n (-4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_m 16 _v3)) (_m 3 _v4)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 3 _v0)) (_m 32 _v3)) (_n 5))))))
private abbrev _cqfbf_34:_F:=(_al (_bo (_p (_g _v0)) (_p (_g _v18))) (_bo (_p (_s _v0 (_n 1))) (_bo (_p (_s _v18 (_n 1))) (_p (_s (_n 1) _v18)))))
private abbrev _cqfbf_35:_F:=(_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 16)))
private abbrev _cqfbf_36:_F:=(_al (_p (_g _v3)) (_p (_g _v5)))
private abbrev _cqfbf_37:_F:=(_al (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_m 3 _v5))) (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v0)) (_m 4 _v4))))
private abbrev _cqfbf_38:_F:=(_al (_p (_s (_s (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v4)) (_m 4 _v0)) (_m 4 _v5))) (_al (_p (_s (_s (_s (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 3 _v5)) _v0) (_m 16 _v3)) (_m 3 _v4))) (_p (_s (_s (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 5 _v5)) (_m 3 _v0)) (_m 32 _v3)))))
private abbrev _cqfbf_39:_F:=(_p (_s (_m 2 _v10) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))))
private abbrev _cqfbf_40:_F:=(_p (_a (_s (_n 1) _v17) (_m 2 _v19)))
private abbrev _cqfbf_41:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_g _v8) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v0) _v2) (_m 6 _v3))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v0) (_m 3 _v5)) (_m 4 _v2)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v8 (_m 4 _v3)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v8 (_m 4 _v3)) _v5) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) _v8)) (_p (_s (_s (_m 2 _v17) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) _v8)))))))))
private abbrev _cqfbf_42:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_g _v8) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v0) _v2) (_m 6 _v3))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v0) (_m 3 _v5)) (_m 4 _v2)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v8 (_m 4 _v3)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v8 (_m 4 _v3)) _v5) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 1))) (_al (_p (_a _v16 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_al (_p (_a (_s (_a (_a (_m 4 _v16) (_m 4 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 4)) (_a (_m 3 _v0) (_n 1))) (_n 1))) (_al (_p (_a (_s (_a (_a (_m 4 _v16) (_m 4 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 4)) (_a (_a (_a (_m 4 _v0) (_m 3 _v5)) (_m 4 _v2)) (_n 1))) (_n 1))) (_al (_p (_s (_a (_a (_m 2 _v16) (_m 2 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 2)) (_s (_a _v8 (_m 4 _v3)) _v5))) (_al (_p (_s (_a (_a (_m 2 _v16) (_m 2 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 2)) (_a (_s (_a _v8 (_m 4 _v3)) _v5) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))))) (_al (_p (_s (_a (_a (_m 2 _v16) (_m 2 (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 2)) _v8)) (_p (_s (_a (_a (_m 2 _v16) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3))) (_n 2)) _v8))))))))))))))
private abbrev _cqfbf_43:_F:=(_al (_p (_s _v3 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_n 11))))
private abbrev _cqfbf_44:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0)) (_p (_a (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v0)) (_m 4 _v4)) (_n 12)))))
private abbrev _cqfbf_45:_F:=(_al (_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n (-3)))) (_al (_p (_s (_n (-5)) (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)))) (_al (_p (_s _v3 (_n 1))) (_al (_p (_s (_n (-1)) _v3)) (_al (_p (_s _v0 (_n 8))) (_al (_p (_s (_n 6) _v0)) (_p (_s _v4 (_n 5)))))))))
private abbrev _cqfbf_46:_F:=(_al (_p (_g _v3)) (_al (_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 1))) (_al (_p (_g _v1)) (_bo (_p (_s (_g _v2) (_n 2))) (_p (_s (_m 3 _v0) (_m 8 _v3)))))))
private abbrev _cqfbf_47:_F:=(_al (_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 1))) (_al (_p (_s _v3 (_n 1))) (_p (_g _v0))))
private abbrev _cqfbf_48:_F:=(_al (_p (_g _v3)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v4)) (_m 4 _v0)) (_n 12))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_m 16 _v3)) (_m 3 _v4)) (_n 11))) (_p (_a (_s (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 3 _v0)) (_m 32 _v3)) (_n 15))))))
private abbrev _cqfbf_49:_F:=(_p (_g (_s (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (_m 2 _v10))))
private abbrev _cqfbf_50:_F:=(_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_al (_p (_s (_n 1) _v8)) (_al (_p (_s _v8 (_n 3))) (_al (_p (_s (_s (_n 3) _v0) _v5)) (_al (_p (_s (_a _v0 _v5) (_n 5))) (_al (_p (_s _v2 (_n 1))) (_al (_p (_s (_g _v2) (_n 1))) (_al (_p (_s (_g _v5) (_n 1))) (_p (_s _v5 (_n 2))))))))))))
private abbrev _cqfbf_51:_F:=(_al (_p (_s _v3 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_n 0))))
section ProofsBetaTapeOne70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJb {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 30 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L (0:ℤ)) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L (ucQ 1 τ)))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1475712 _v4)) (_m 195726 _v5)) (_m 1468734 _v3)) (_m 2779415 _v15)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 6291243))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_13) (_L _cqfbf_28))) (_B 6 (_B 5 (_L (_p _v15)) (_L _cqfbf_18)) (_B 7 (_L (_p _v5)) (_L _cqfbf_0)))) (_B 12 (_B 10 (_B 9 (_L _cqfbf_3) (_L _cqfbf_29)) (_B 11 (_L (_p _v1)) (_L _cqfbf_1))) (_B 14 (_B 13 (_L _cqfbf_4) (_L (_p _v0))) (_B 15 (_L (_p _v6)) (_B 16 (_L _0) (_L _0)))))) (_J 8 (_V 9 0xddd70a383d411038b02fc8e0e3c59a4f83882a69170e101342403831684800e080db67c3810100) (_C 2 (-1) (_J 9 (_Z 8 9) (_J 9 (_V 10 0x1812d003900610e10e39acc77038b2684800e24539f88387765c320e16ca0dbc3849d9f800e085ffd643810700) (_V 10 0xe12d00390ddd70a383d411038b05a1200e246d0828802fc8e0e1ca9a45c3840200000e0c0db67c3810100))) (_V 10 0x63ff3d049006eeb80e3895f2a038d7a82200e305f91c0387015348b812144a129c383b424000e086db3e03810800))) 15 ⟨⟨⟨⟨bad,f10⟩,⟨f13,f14⟩⟩,⟨⟨f15,f16⟩,⟨f18.1,f18.2⟩⟩⟩,⟨⟨⟨f19,f22⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f7⟩,⟨f9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJc {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 30 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L t) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (a/2)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L (ucQ 1 τ)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1475712 _v4)) (_m 195726 _v5)) (_m 1468734 _v3)) (_m 2779415 _v15)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 3002490))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_13) (_L _cqfbf_30))) (_B 6 (_B 5 (_L (_p _v15)) (_L _cqfbf_18)) (_B 7 (_L _cqfbf_31) (_L (_p _v5))))) (_B 12 (_B 10 (_B 9 (_L _cqfbf_0) (_L _cqfbf_3)) (_B 11 (_L _cqfbf_43) (_L _cqfbf_44))) (_B 14 (_B 13 (_L _cqfbf_32) (_L _cqfbf_45)) (_B 15 (_L _cqfbf_10) (_B 16 (_L _cqfbf_11) (_L (_p _v1))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L _cqfbf_1) (_L _cqfbf_4)) (_B 20 (_L _cqfbf_2) (_L _cqfbf_5))) (_B 23 (_B 22 (_L (_p _v0)) (_L (_p _v3))) (_B 24 (_L (_p _v6)) (_L _0)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 9 (_J 12 (_C 4 (-1) (_C 8 (-1) (_V 5 0x21a0115011301070102) (_C 12 0 (_C 2 (-1) (_V 6 0x141c101b08160811080e010c) (_V 10 0x1812d0039cddd70a5c9a12003950f50440e440bf2383983cedbe0e24a9a45c3841684800e080db67c3810100)) (_C 8 0 (_V 7 0x21c021b01130110010f01070102) (_C 12 1 (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-1) (_C 2 (-2) (_V 6 0x141f101d08160811080e010c) (_V 11 0x604b400e7d34240039bddd70a5c5cd0f03902684800e3c0bf2383983cedbe0e24a9a45c3841684800e080db67c3810100)) (_V 9 0x1342400e7b775c2970f50440e440bf23839816693e0e24a9a45c3841684800e080db67c3810100)) (_C 8 1 (_V 7 0x21e021d01130110010f01070102) (_C 12 2 (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-1) (_C 2 (-3) (_V 6 0x101f142108160811080e010c) (_V 12 0xb9a1e039e1ea0880e76bef0299604b400e87775c29717343c0e503d411038f1a30ca0e60f3b6f83892a69170e100db67c3810100)) (_V 9 0x1342400e83775c2970f50440e440bf23839816693e0e24a9a45c3841684800e080db67c3810100)) (_C 8 2 (_V 7 0x220021f01130110010f01070102) (_J 10 (_Z 9 10) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-1) (_J 13 (_V 2 0x421010d) (_J 13 (_V 6 0x22001190114010d010a0118) (_J 13 (_Z 9 13) (_J 13 (_Z 13 22) (_J 13 (_V 3 0x421010d010a) (_J 13 (_V 5 0x22001190114010d0118) (_Z 13 25))))))) (_V 9 0x1342400e87775c2970f50440e440bf23839816693e0e24a9a45c3841684800e080db67c3810100)))))))))) (_C 8 0 (_V 11 0x1ea0880e68975310399ddd70a5c3d41103930f50440e4813424038c16693e0e24314ed83872a69170e100db67c3810100) (_C 12 0 (_V 12 0xb4240039b2d09000e6b775c2971684800e509753103911684800e3813424038c19810e0e6059a4f83892a69170e100db67c3810100) (_C 2 (-2) (_J 10 (_Z 9 10) (_C 12 1 (_V 6 0x101d141c08160811080e010c) (_V 11 0x9a1200e745a1200399ddd70a5c29fed039104d0900e3c13424038a02fc8e0e6059a4f83892a69170e100db67c3810100))) (_V 11 0x604b400e7134240039b1684800e67775c29717343c0e409a120038f02fc8e0e60f3b6f83892a69170e100db67c3810100))))) (_Z 9 25)) (_J 12 (_C 8 0 (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-2) (_V 2 0x41a010c) (_C 2 0 (_V 7 0x141b10190813010c081808090802) (_V 10 0x63ff3d049b06eeb80e5c95f2a03957a82200e484a129c38c17e4700e20054d22e0485b424000e086db3e03810800))) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-2) (_V 2 0x41a010c) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_J 6 (_V 11 0xbd27d40e6d7e6e1039a871b000e640a6614397438d800e50b7c33039270a4aa0e6005c787684867f3b450e102923743810300) (_J 6 (_V 9 0x1342400e6b775c2970f50440e440bf23838813ffd90e18a9a45c3851684800e080db67c3810100) (_V 9 0x1342400e6b775c2970f50440e444fff6438902fc8e0e20a9a45c3861684800e080db67c3810100))) (_C 2 (-1) (_J 11 (_Z 9 11) (_J 11 (_V 10 0x1812d0039c0610e10e5dacc7703912684800e2c539f88388765c320e16ca0dbc3849d9f800e085ffd643810700) (_V 10 0xe12d0039c0800000e6b775c2970f50440e4416848038b1b420a240bf2383882a69170e100db67c3810100))) (_V 11 0xae11d90e704a129c39b5a12000e6406eeb83972d09000e5035ed6439211252f0e45161b0c38854d22e0e141b6cf83810200))))) (_V 10 0x3775c29707343c0e543d41103921684800e300bf23838816693e0e144fff6438404d0900e0c0db67c3810100))) 24 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f13,f14⟩⟩,⟨⟨f15,f16⟩,⟨f17,f18.1⟩⟩⟩,⟨⟨⟨f18.2,f19⟩,⟨f21,f22⟩⟩,⟨⟨f25,f26⟩,⟨f3.1,⟨f3.2,f4.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f4.2,f5⟩,⟨f6.1,f6.2⟩⟩,⟨⟨f7,f8⟩,⟨f9,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJd {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 30 (_B 9 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_B 8 (_L m) (_L t))))) (_B 14 (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L (0:ℤ)) (_B 13 (_L (a/2)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L (ucQ 1 τ))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L (if (1:ℤ) ≤ a then (1:ℤ) else 0))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1475712 _v4)) (_m 195726 _v5)) (_m 1468734 _v3)) (_m 2779415 _v15)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_m 283376 _v18)) (_n 0))))) (_B 2 (_L (_p _v7)) (_L _cqfbf_2))) (_B 5 (_B 4 (_L (_p (_s (_a (_a _v0 _v4) _v5) (_m 2 _v8)))) (_L (_p _v3))) (_B 6 (_L (_p _v4)) (_L _cqfbf_14)))) (_B 11 (_B 9 (_B 8 (_L (_p _v15)) (_L _cqfbf_18)) (_B 10 (_L (_p _v5)) (_L _cqfbf_0))) (_B 13 (_B 12 (_L _cqfbf_3) (_L _cqfbf_33)) (_B 14 (_L (_al (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_n 0))) (_p (_a (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v0)) (_m 4 _v4)) (_n (-4)))))) (_L _cqfbf_34))))) (_B 22 (_B 18 (_B 16 (_L (_p (_s (_n 1) _v18))) (_B 17 (_L _cqfbf_10) (_L _cqfbf_11))) (_B 20 (_B 19 (_L (_p _v1)) (_L _cqfbf_1)) (_B 21 (_L _cqfbf_4) (_L (_p _v0))))) (_B 26 (_B 24 (_B 23 (_L (_p _v6)) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 14 (_J 11 (_V 11 0xddd70a583d41103940452f00e5c3d411038e02fc8e0e6059a4f838b2a69170e1c1342403861684800e140db67c3810100) (_J 12 (_Z 11 12) (_J 12 (_C 2 0 (_V 4 0x1419080e080b0106) (_V 11 0x18ffcf412641bbae0396257ca80e55ea08803942297800e5c5f91c038a015348b812204a129c386b424000e146db3e03810800)) (_J 12 (_V 11 0xddd70a581342403950f50440e4c114bc039704d0900e30da7f0838b02fc8e0e28a9a45c38724f6300e140db67c3810100) (_V 11 0xddd70a5839c6c03950f50440e4c114bc039704d0900e320ea30838b02fc8e0e28a9a45c3871684800e140db67c3810100))))) (_J 11 (_J 13 (_C 8 0 (_V 5 0x21a010e010901050102) (_C 2 (-1) (_C 8 1 (_V 7 0x101c141b08090106080508040802) (_C 12 1 (_V 13 0x2d09000e74b4240039cddd70a589753103931684800e40114bc038f19810e0e6459a4f838b2a69170e1c1342403861684800e0c0db67c3810100) (_V 12 0x26848039dddd70a5829fed039304d0900e44114bc038f04d0900e340bf23839916693e0e2ca9a45c3871684800e140db67c3810100))) (_V 11 0x604b400e6f775c2960f50440e4c114bc03982684800e380bf2383993cedbe0e2ca9a45c3871684800e140db67c3810100))) (_V 11 0xddd70a583d41103930452f00e604d090038e04d0900e340bf23839916693e0e2ca9a45c3870342400e140db67c3810100)) (_J 13 (_J 12 (_Z 11 12) (_J 12 (_C 4 1 (_C 8 1 (_C 1 0 (_V 11 0xf50440e73775c2960452f00e604d090038e04d0900e300bf23838a16693e0e204fff643870342400e140db67c3810100) (_C 2 0 (_V 7 0x141d0e1b010d0719080b07050702) (_V 11 0x18ffcf412741bbae03967a82200e4c8a5e003989ffec80e385f91c038a015348b812204a129c386b424000e146db3e03810800))) (_V 12 0x9a120039b1000000e6b775c2960f50440e4c114bc038f04d0900e3058fb3838a16693e0e204fff643871342400e0c0db67c3810100)) (_V 10 0x5a120039addd70a583d41103930452f00e3c0bf23838a16693e0e204fff6438704d0900e180db67c3810100)) (_J 12 (_V 11 0xddd70a583d41103930452f00e6013424038e04d0900e30da7f0838b02fc8e0e28a9a45c38724f6300e140db67c3810100) (_V 11 0xddd70a583d41103930452f00e6039c6c038e04d0900e320ea30838b02fc8e0e28a9a45c3871684800e140db67c3810100)))) (_C 4 1 (_C 8 1 (_C 1 0 (_V 11 0xf50440e73775c2960452f00e604d090038e04d0900e340bf23838a16693e0e204fff643870342400e140db67c3810100) (_C 2 0 (_V 11 0x604b400e7440000039addd70a583d41103930452f00e3c26848038d101b420e2c0bf23838a2a69170e1c0db67c3810100) (_V 11 0x18ffcf412741bbae03967a82200e4c8a5e003989ffec80e385f91c038a015348b812204a129c386b424000e146db3e03810800))) (_V 12 0x9a120039b1000000e6b775c2960f50440e4c114bc038f04d0900e3458fb3838a16693e0e204fff643871342400e0c0db67c3810100)) (_V 10 0x5a120039addd70a583d41103930452f00e3c0bf23838a16693e0e204fff6438704d0900e180db67c3810100))))) 23 ⟨⟨⟨⟨bad,⟨f10,f111.1⟩⟩,⟨⟨f111.2,f112⟩,⟨f13,f14⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f18.1,f18.2⟩⟩,⟨⟨f19,f20⟩,⟨f23,f25⟩⟩⟩⟩,⟨⟨⟨f26,⟨f3.1,f3.2⟩⟩,⟨⟨f4.1,f4.2⟩,⟨f5,f7⟩⟩⟩,⟨⟨⟨f9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJe {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f117 : 0 ≤ -τ ∨ 0 ≤ τ-2 ∨ 0 ≤ -ρ ∨ 0 ≤ ρ-2 ∨ 0 ≤ H-1 := by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 30 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L t) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L (ucQ 1 τ)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1475712 _v4)) (_m 195726 _v5)) (_m 1468734 _v3)) (_m 2779415 _v15)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 3936928))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_2) (_B 4 (_L (_p (_s (_a (_a _v0 _v4) _v5) (_m 2 _v8)))) (_L (_al (_p (_g _v3)) (_al (_p (_s _v3 (_n 2))) (_al (_p (_g _v2)) (_al (_p (_s _v2 (_n 2))) (_p (_s _v4 (_n 1))))))))))) (_B 7 (_B 6 (_L (_p _v4)) (_L _cqfbf_35)) (_B 8 (_L (_p _v15)) (_B 9 (_L _cqfbf_18) (_L _cqfbf_31))))) (_B 15 (_B 12 (_B 11 (_L (_p _v5)) (_L _cqfbf_0)) (_B 13 (_L _cqfbf_3) (_B 14 (_L (_p (_s _v0 (_n 1)))) (_L (_p (_g (_s _v0 (_n 1)))))))) (_B 17 (_B 16 (_L (_p _v1)) (_L _cqfbf_1)) (_B 18 (_L (_p _v6)) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_V 9 0xddd70a443d411039002fc8e0e4859a4f838c2a69170e1c1342403861684800e140db67c3810100) (_J 4 (_Z 4 12) (_J 4 (_J 9 (_Z 4 9) (_J 9 (_V 9 0xddd70a443d411039002fc8e0e2c4fff643892a69170e201342403861684800e140db67c3810100) (_V 9 0xddd70a443d411039002fc8e0e2ca9a45c38904d0900e185a120038513ffd90e100db67c3810100))) (_J 4 (_V 4 0x80e080c01061404) (_J 4 (_V 10 0x1bbae03917a82200e427ffb2038d17e4700e2c054d22e04881284a70e1ad09000385018ffcf412106db3e03810800) (_C 8 1 (_V 5 0x213010d011201040102) (_V 11 0x2d09000e4f775c2910f50440e405a120038e19810e0e2c59a4f838813ffd90e1c1342403861684800e0c0db67c3810100))))))) 18 ⟨⟨⟨⟨bad,f10⟩,⟨f111.1,⟨f111.2,f117⟩⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩,⟨⟨⟨f18.1,f18.2⟩,⟨f19,⟨f21.1,f21.2⟩⟩⟩,⟨⟨f4.1,f4.2⟩,⟨f9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJf {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 exact _go 34 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L t) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (a/2)) (_L (ρ/2))) (_B 15 (_L (0:ℤ)) (_L (ucQ 1 τ)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1475712 _v4)) (_m 195726 _v5)) (_m 1468734 _v3)) (_m 2779415 _v15)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 0))))) (_L (_p _v7))) (_B 3 (_L (_p _v3)) (_L _cqfbf_15))) (_B 6 (_B 5 (_L _cqfbf_16) (_L (_p _v4))) (_B 7 (_L _cqfbf_14) (_L (_p _v15))))) (_B 12 (_B 10 (_B 9 (_L _cqfbf_18) (_L _cqfbf_31)) (_B 11 (_L (_p _v5)) (_L _cqfbf_0))) (_B 14 (_B 13 (_L _cqfbf_36) (_L (_al (_p (_s _v3 (_n 1))) (_al (_p (_g _v1)) (_p (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_n 1))))))) (_B 15 (_L _cqfbf_37) (_B 16 (_L _cqfbf_46) (_L _cqfbf_47)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L _cqfbf_10) (_L _cqfbf_11)) (_B 20 (_L _cqfbf_38) (_L (_p _v1)))) (_B 23 (_B 22 (_L _cqfbf_1) (_L _cqfbf_4)) (_B 24 (_L _cqfbf_2) (_B 25 (_L _cqfbf_5) (_L (_p _v0)))))) (_B 30 (_B 28 (_B 27 (_L (_p _v6)) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_C 5 0 (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_C 3 0 (_V 10 0x2f6f76839d4c91540e700a661439a2df0cc0e590e6ea838a7f3b450e1c491704386438d800e142923743810300) (_C 2 0 (_J 14 (_J 9 (_V 5 0xd1e071c010e040a0609) (_J 9 (_V 9 0x2fc8e0e6f775c29a0f50440e544fff643892a69170e201342403861684800e140db67c3810100) (_V 9 0x13ffd90e740bf23839bddd70a683d41103952a69170e241342403861684800e140db67c3810100))) (_J 15 (_Z 15 29) (_J 15 (_J 9 (_V 5 0xc1e081c010f080a0809) (_J 9 (_V 9 0x2fc8e0e6f775c29a0f50440e5413424038f13ffd90e24a9a45c3881684800e140db67c3810100) (_V 9 0x13ffd90e740bf23839bddd70a683d411039504d0900e3ca9a45c3891684800e140db67c3810100))) (_J 15 (_V 10 0xe12d0039e1b420a740bf23839bddd70a683d411038f05a1200e38a9a45c3870200000e180db67c3810100) (_V 4 0x141c041f140a0106))))) (_V 10 0x63ff3d049e17e4700e6c1bbae039a257ca80e65ea0880396015348b812204a129c386b424000e146db3e03810800))) (_J 14 (_J 13 (_J 19 (_V 10 0x604b4039c0c9dae0e6f775c29a0f50440e540e71b0393101b420e34a9a45c3870812d00e140db67c3810100) (_J 19 (_V 10 0x1da10039c17ba0e0e6f775c29a0f50440e5411c7003933c8cc20e34a9a45c38723d9c00e140db67c3810100) (_V 10 0x1812d0039ccf85460e6c1154cc39a4c91540e544d090039302924bca12375035cc3877096800e1444906c3810500))) (_J 13 (_J 16 (_J 19 (_V 10 0x38071b039c896dd80e6c3775c039a219ddd0e4c80da10390f504400e340a9a45c0487e1d08c0e14db67c03811000) (_J 19 (_V 10 0x38071b039c03c200e8126d84384039a8677740e4c06264bb449006b31dc012344a37e8404870b6d5e5c121405ffd6404817000) (_V 10 0x38071b039c02af2538126d154cc039a2cd27c0e4c0524979449004c91540123435035cc0487070968001214044906c04815000))) (_J 16 (_J 19 (_V 10 0x604b4039c0c9dae0e6f775c29a039c6c0e4c406d083900f50440e34a9a45c3870812d00e140db67c3810100) (_J 19 (_V 10 0x1da10039c17ba0e0e6f775c29a0471c00e4cf233083900f50440e34a9a45c38723d9c00e140db67c3810100) (_V 10 0x1812d0039ccf85460e6c1154cc39a1342400e4c0a492f284904c91540e375035cc3877096800e1444906c3810500))) (_V 10 0x38071b039c010fe54c126c3775c039a8677740e43d4110038d02a69170121d075184386016848001214db67c03811000))) (_C 0 0 (_V 10 0x5edeed049de01c6c0e70043f953049b0ddd700e6bd4110039641d4610e340a9a45c0487016848001214db67c03811000) (_C 8 0 (_V 5 0x21e011d0117010a0105) (_C 3 0 (_J 19 (_V 11 0x9ce0b20e7eb67e0039e54e7e20e6c18438439a56cfc00e61acc77039511b3f00e4c40000038e0128dfa1121c5ffd643810700) (_J 19 (_C 12 0 (_V 12 0xb424003a016693e0e7cb4240039e19810e0e6f775c29a1684800e609753103951684800e4413424038d2a69170e1c0db67c3810100) (_C 13 (-1) (_C 8 1 (_V 8 0x282110220817010d080a080514040802) (_V 11 0x16693e0e7c2684803a2163ece0e6f775c29a04d0900e603d411039504d0900e38a9a45c38711b3f00e140db67c3810100)) (_V 12 0x3025a003a14d09000e80f3b6f839f02fc8e0e6f775c29a17343c0e509a12003922a69170e1c5a1200385604b400e0c0db67c3810100))) (_V 11 0x1ce3600e78a6043839bddd70a6839c6c03980f50440e541342403932a69170e1c204b4038583a8c20e080db67c3810100))) (_J 19 (_V 10 0x406d0839f1812d00e703276b839bddd70a683d4110395039c6c0e4ca9a45c3870812d00e140db67c3810100) (_J 19 (_V 10 0xf2330839f0768400e705ee83839bddd70a683d41103950471c00e4ca9a45c38723d9c00e140db67c3810100) (_V 10 0xa492f2849f604b400e733e151839b0455330e693245503951342400e4f5035cc3877096800e1444906c3810500)))))))) (_J 13 (_V 10 0x604b4039c1b0f5e0e6f775c29a0f50440e540e71b038e101b420e34a9a45c3870812d00e140db67c3810100) (_J 13 (_V 10 0x38071b039c010fe54c126c3775c039a219ddd0e3bd4110038d02a69170121c80da10386e1d08c0e14db67c03811000) (_C 0 0 (_V 10 0x5edeed049de01c6c0e70043f953049b0ddd700e6bd4110039641d4610e340a9a45c0487016848001214db67c03811000) (_C 8 0 (_V 5 0x21e011d0117010a0105) (_C 3 0 (_V 11 0x16693e0e7c5a120039e0e3ece0e6f775c29a0b42400e603d411039502d0900e3808000038d2a69170e1c0db67c3810100) (_V 10 0x406d0839f1812d00e706c3d7839bddd70a683d4110395039c6c0e38a9a45c3870812d00e140db67c3810100)))))))) (_C 8 0 (_V 5 0x21c011b011901170105) (_J 12 (_J 13 (_Z 12 13) (_J 13 (_J 16 (_V 9 0xddd70a681342403900f50440e3459a4f838c02fc8e0e2ca9a45c3871684800e140db67c3810100) (_J 16 (_Z 12 16) (_V 11 0x2d09000e73775c29a1684800e605a12003900f50440e3459a4f838c19810e0e2ca9a45c38704d0900e180db67c3810100))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) 1 (_V 11 0xbd27d40e761c6c0039c70a4aa0e6c0a661439a438d800e60b7c33039617e6e10e3405c7876848c7f3b450e1c2923743810300) (_C 2 (-1) (_C 13 (-1) (_C 0 2 (_V 4 0x820141e010d0802) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 2 0x421010d) (_V 9 0x1342400e87775c29a0f50440e5459a4f838c02fc8e0e2ca9a45c3871684800e140db67c3810100))) (_V 3 0x21f011e0103)) (_V 11 0x604b400e78b4240039cddd70a684000003991684800e603d41103953cedbe0e3066043838b2a69170e1c0db67c3810100))))) (_Z 12 27)))) 27 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f112,f12.1⟩⟩,⟨⟨f12.2,f13⟩,⟨f14,f15⟩⟩⟩,⟨⟨⟨f16,f17⟩,⟨f18.1,f18.2⟩⟩,⟨⟨f19,f20⟩,⟨f21,⟨f23,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f3.1,f3.2⟩,⟨f30,f4.1⟩⟩,⟨⟨f4.2,f5⟩,⟨f6.1,⟨f6.2,f7⟩⟩⟩⟩,⟨⟨⟨f9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uBYh {j:ℕ} (lev:True) :
 uAC6 ⟨315536,1475712,0,-195726,-1468734,2779415,0⟩ ulU 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJb s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJc s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJd s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJe s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJf s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeOne70

section ProofsBetaTapeLater70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJV {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f27 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f28 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f29 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f32 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f33 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f34 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 31 (_B 10 (_B 5 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_B 4 (_L τ) (_L H)))) (_B 7 (_B 6 (_L y) (_L i)) (_B 8 (_L m) (_B 9 (_L t) (_L (ucQ 2 τ)))))) (_B 15 (_B 12 (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2))) (_B 13 (_L (0:ℤ)) (_B 14 (_L (ρ/2)) (_L (t/2))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L ((a+y+ρ-2*τ+t)/2)) (_B 19 (_L (0:ℤ)) (_L ((a+y+ρ-2*τ+t)/4))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217232 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 2262144 _v4)) (_m 274996 _v5)) (_m 2255169 _v3)) (_m 2904316 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 6291243))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_6) (_B 4 (_L _cqfbf_12) (_L _cqfbf_7)))) (_B 7 (_B 6 (_L _cqfbf_39) (_L _cqfbf_17)) (_B 8 (_L (_p (_s (_m 2 _v14) _v8))) (_B 9 (_L _cqfbf_15) (_L _cqfbf_16))))) (_B 15 (_B 12 (_B 11 (_L _cqfbf_13) (_L _cqfbf_28)) (_B 13 (_L (_p _v9)) (_B 14 (_L _cqfbf_8) (_L _cqfbf_9)))) (_B 18 (_B 16 (_L (_p _v5)) (_B 17 (_L _cqfbf_0) (_L _cqfbf_3))) (_B 19 (_L (_al (_p (_g _v3)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v4)) (_m 4 _v0)) (_n 16))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_m 16 _v3)) (_m 3 _v4)) (_n 13))) (_p (_a (_s (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 3 _v0)) (_m 32 _v3)) (_n 20))))))) (_B 20 (_L _cqfbf_29) (_L _cqfbf_23)))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L _cqfbf_24) (_L (_p (_s _v17 (_m 2 _v19))))) (_B 24 (_L _cqfbf_40) (_B 25 (_L _cqfbf_41) (_L (_p _v1))))) (_B 28 (_B 27 (_L _cqfbf_1) (_L _cqfbf_4)) (_B 29 (_L _cqfbf_2) (_B 30 (_L _cqfbf_5) (_L (_p _v0)))))) (_B 36 (_B 33 (_B 32 (_L (_p _v6)) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_J 17 (_V 9 0xddd70a7c3d411039a0432340e8089a5043912c50fc0e300d424038b2284800e280db67c3810100) (_C 11 0 (_V 3 0x22101110103) (_C 10 (-2) (_C 2 0 (_J 14 (_V 6 0xc2310220820080e010b0805) (_J 14 (_J 19 (_Z 17 19) (_J 19 (_V 10 0x1092d003a30610e10e7dacc77039a1a84800e4c757db03905fda9d0e3804d8db9048df19f800e285ffd643810700) (_V 10 0x1092d003a3ddd70a7c3d411039a06a1200e4c10c8d0390246c3b0e38b143f038d0800000e280db67c3810100))) (_V 10 0x4f3dd83a1ddd70a7c3d411039a0432340e40b143f038e0350900e2c8a120038a09e7bb0e080db67c3810100))) (_C 11 1 (_V 11 0x79db820e91092d003a3ddd70a7c2cd0f039e0f50440e6c10c8d03902c50fc0e308a120038a3cedc10e0c0db67c3810100) (_J 14 (_V 3 0x224010e0102) (_J 14 (_C 11 2 (_V 3 0x225010e0103) (_C 13 0 (_J 19 (_Z 17 19) (_J 19 (_V 12 0x2125a003a6bfb53a0e9418438439f6b31dc0e686a12003931d5f6c0e4004d8db9048df19f800e29092d003895fda9d0e085ffd643810700) (_V 12 0x2125a003a648d8760e97775c29f0f50440e681a84803930432340e40b143f038d0800000e29092d00389246c3b0e080db67c3810100))) (_C 10 (-5) (_C 3 6 (_V 11 0x109cc50ea2125a003a6ddd70a7c2cd0f039e0f50440e6c10c8d03902c50fc0e348a120038a424b400e200db67c3810100) (_C 11 3 (_V 3 0x12802290103) (_J 19 (_Z 17 19) (_J 19 (_V 11 0x13cf760ea7775c29f0350900e6c2ffed039a0350900e4c10c8d03902c50fc0e348a120038a09e7bb0e080db67c3810100) (_V 11 0x13cf760ea7775c29f0d42400e6c08381039a0350900e4c10c8d03902c50fc0e3455090038a09e7bb0e080db67c3810100))))) (_V 12 0x84e6283a7e7f3760e9806eeb839f05cbb30e787a822039b19012d0e416287e038d4509000e29cfe6ec388109cc50e101b6cf83810200)))) (_V 10 0x3186a703a306eeb80e7d3cf76039b2b44480e68864680390016287e0123842731438b0114240012286db3e03810800))))) (_C 19 (-1) (_J 24 (_Z 17 24) (_J 24 (_V 5 0x11e011c02180120010a) (_J 24 (_V 6 0x22210210118011001040802) (_J 24 (_V 6 0x82210210118011004040802) (_J 24 (_V 13 0x8496800e88100306f84a1ddd70a7cdc5c1039c0f50440e6db8b8203987d94780e40b143f038c599b840e29092d00384020060df12080db67c3810100) (_J 24 (_V 13 0x160f2901288100306f84a1ddd70a7cdc5c1039c0f50440e6db8b8203987d94780e40b143f038c599b840e2ac1e520384020060df12080db67c3810100) (_J 24 (_V 4 0x423011802170115) (_V 15 0x1b8b820128c0583ca404a28f517e0e87775c29f3717040e703d411039b6e2e080e637170403970f66700e40b143f038c599b840e2ac1e52038447a8bf0e080db67c3810100)))))))) (_C 2 (-1) (_J 19 (_Z 17 19) (_J 19 (_J 18 (_Z 17 18) (_J 18 (_V 10 0x1092d003a4ddd70a7c3d411039a06a1200e4810c8d039007e4c10e3491b0ec38c0800000e280db67c3810100) (_J 18 (_V 11 0x424b400e90068f5dc84a10610e10e7dacc77039a1a84800e48757db0390013636e412300504b40048ad1ebb90e085ffd643810700) (_V 11 0xc6e1c00e9017a079d84a10455330e7d32455039a1a84800e4853ec10390dd94ec0e32b25a0038a02f40f3b120844906c3810500)))) (_V 10 0x1092d003a4ddd70a7c3d411039a06a1200e4c10c8d039007e4c10e3491b0ec38c0800000e280db67c3810100))) (_C 0 1 (_V 14 0x123b1803a501092d00128e3d45f83a1ddd70a7c84968039d0f50440e6a125a00396424b400e519e8c503902c50fc0e30057b8038a47a8bf0e080db67c3810100) (_C 14 0 (_V 6 0x4260125011c0120010a0207) (_V 14 0x1c1dd883a673f9bb0e9109cc503a301bbae0e7c91b0ec39d1ea0880e6884e628396109cc50e50f5b5a039058a1f80e3482731438a383bb10e181b6cf83810200)))))))) 32 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f11.1,⟨f11.2,f113.1⟩⟩⟩,⟨⟨f113.2,f114.1⟩,⟨f114.2,⟨f12.1,f12.2⟩⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f19.1,⟨f19.2,f20⟩⟩,⟨f21,⟨f23,f27.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27.2,f29.1⟩,⟨f29.2,⟨f36,f4.1⟩⟩⟩,⟨⟨f4.2,f5⟩,⟨f6.1,⟨f6.2,f7⟩⟩⟩⟩,⟨⟨⟨f9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJW {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f34 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f35 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f38 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f39 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f40 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f42 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 35 (_B 10 (_B 5 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_B 4 (_L τ) (_L H)))) (_B 7 (_B 6 (_L y) (_L i)) (_B 8 (_L m) (_B 9 (_L t) (_L (ucQ 2 τ)))))) (_B 15 (_B 12 (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2))) (_B 13 (_L (a/2)) (_B 14 (_L (0:ℤ)) (_L (t/2))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L ((a+y+ρ-2*τ+t)/2)) (_B 19 (_L (0:ℤ)) (_L ((a+y+ρ-2*τ+t)/4))))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217232 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 2262144 _v4)) (_m 274996 _v5)) (_m 2255169 _v3)) (_m 2904316 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 3002490))))) (_B 2 (_L (_p _v7)) (_L _cqfbf_6))) (_B 4 (_L _cqfbf_12) (_B 5 (_L _cqfbf_13) (_L _cqfbf_30)))) (_B 9 (_B 7 (_L (_p _v9)) (_B 8 (_L _cqfbf_8) (_L _cqfbf_9))) (_B 11 (_B 10 (_L _cqfbf_19) (_L (_p _v5))) (_B 12 (_L _cqfbf_0) (_L _cqfbf_3))))) (_B 20 (_B 16 (_B 14 (_L _cqfbf_48) (_B 15 (_L _cqfbf_43) (_L _cqfbf_32))) (_B 18 (_B 17 (_L _cqfbf_10) (_L _cqfbf_11)) (_B 19 (_L _cqfbf_7) (_L _cqfbf_49)))) (_B 23 (_B 21 (_L _cqfbf_17) (_B 22 (_L _cqfbf_25) (_L _cqfbf_23))) (_B 25 (_B 24 (_L _cqfbf_24) (_L (_p (_s _v17 (_m 2 _v19))))) (_B 26 (_L _cqfbf_40) (_L (_p _v1))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L _cqfbf_1) (_B 29 (_L _cqfbf_41) (_L (_al (_p (_g _v3)) (_al (_p (_s (_g _v8) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v0) _v2) (_m 6 _v3))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v0) (_m 3 _v5)) (_m 4 _v2)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v8 (_m 4 _v3)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v8 (_m 4 _v3)) _v5) (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)))) (_n 1))) (_al (_p _v17) (_p (_s (_m 2 _v19) _v17)))))))))))) (_B 32 (_B 31 (_L _cqfbf_4) (_L _cqfbf_2)) (_B 33 (_L _cqfbf_5) (_L (_p _v0))))) (_B 37 (_B 35 (_L (_p _v3)) (_B 36 (_L (_p _v6)) (_L _cqfbf_50))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 5 0x2250121011f010a0104) (_J 12 (_J 15 (_C 2 (-1) (_C 0 1 (_V 4 0x82814270822010f) (_C 8 0 (_V 5 0x2290128011f010a0104) (_C 14 0 (_V 3 0x22a01290115) (_J 14 (_Z 12 14) (_C 17 1 (_V 13 0x730f000eaff484003aaddd70a8c8a12003a00f50440e6ce61e003977e90800e5018c3c038f7e75410e304b433038a2c50fc0e180db67c3810100) (_C 19 0 (_V 3 0x22c012b0119) (_C 12 1 (_V 13 0x8a12000ea91424003adddd70a8c8a12003a031d4c40e6d1424003942284800e400d424038f26b6b40e9889a50438c2c50fc0e180db67c3810100) (_C 0 4 (_V 13 0x8a12000ea8c753103ae1ea0880eb7775c2a32284800e811424003940f50440e440d424038f26b6b40e9889a50438c2c50fc0e180db67c3810100) (_C 10 1 (_V 6 0x282f0c2e1413010f200c140a) (_C 2 (-3) (_C 12 3 (_C 14 1 (_V 8 0x4320130022f0222011f021501120104) (_V 14 0x22848003b29496800ec6125a003afddd70a8d1ea2fc3a22284800e81666e1039b4509000e51092d003924a4b400e41a407d03a62c50fc0e180db67c3810100)) (_C 8 3 (_V 7 0x2320231011f011a0111010a0104) (_C 19 1 (_V 14 0xf927d404b301c842d412c96f86603b10299850e8d9e36003a001f24fa81267e49f503972df0cc0e44599b8438f01f5e1e31232140ee038a84f2f40e182923743810300) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-1) (_V 12 0x2e843403b44509000ec87a82203b1ddd70a8c8a12003a00f50440e44c7531038e26b6b40e9889a50438c2c50fc0e180db67c3810100) (_C 14 2 (_C 2 (-4) (_V 8 0x143620350822081f1015010f080a0804) (_V 11 0x424b400ed8d424003b1ddd70a8c2cd0f039a1a84800e4410c8d03a63cedc10e30b143f03862284800e100db67c3810100)) (_V 12 0x3509003b5ddd70a8c0d42403a00f50440e6c1a84803940350900e381e0b103a62269410e30b143f03861f33f00e100db67c3810100)))))) (_V 11 0x27c6c00ec0d424003afddd70a8c3d411039b1a84800e487adad03a607e4c10e30b143f03862284800e100db67c3810100))))))))))) (_V 10 0x1092d003a7ddd70a8c2cd0f03a10f50440e7810c8d03a63cedc10e30b143f03862284800e100db67c3810100)) (_Z 12 39)) (_J 15 (_C 11 0 (_V 3 0x227010c0103) (_C 2 0 (_J 13 (_Z 12 13) (_J 13 (_C 14 0 (_V 9 0x202914281027081f1015010f082608040802) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-2) (_V 2 0x42a010f) (_C 0 1 (_V 5 0x82b14281027010f0802) (_C 12 0 (_V 4 0x22c012b011b0110) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-1) (_C 10 (-1) (_C 3 2 (_V 6 0xc2b202f282e1413010f1426) (_C 11 1 (_V 3 0x230012f0103) (_V 12 0x1892d003a848d8760ec04000003aeddd70a8c3d411039b0800000e4c22848038d03cdcc0e98b143f0387246c3b0e080db67c3810100))) (_V 12 0x1cd15f83a7730f000eb8830f003adddd70a8c3d411039b3987800e4822848038d3db9b40e2cb143f038639a2bf0e080db67c3810100)) (_J 36 (_V 3 0x22701240102) (_J 36 (_C 11 1 (_V 3 0x22e01240103) (_J 8 (_V 3 0x22e01080102) (_J 8 (_V 10 0x1092d003a8ddd70a8c3d411039b06a1200e3410c8d038b246c3b0e20b143f03870800000e100db67c3810100) (_V 10 0x4f3dd83aeddd70a8c3d411039b0350900e3c10c8d038b2c50fc0e208a120038409e7bb0e080db67c3810100)))) (_J 36 (_V 3 0x22901240114) (_J 36 (_C 14 1 (_V 3 0x22e01240115) (_V 12 0xd424003aeddd70a8c3509003a00f50440e6c6a12003940350900e3445d1d038b2269410e1c279eec3860800000e100db67c3810100)) (_J 36 (_V 13 0x1ea0880eb22848003a90d42400eb4c753103a4ddd70a8c8a12003a04509000e503d41103910b1e100e9889a50438709e7bb0e180db67c3810100) (_J 36 (_C 12 1 (_V 5 0x22e0124011b0110010b) (_C 10 0 (_E (_s (_a _v8 (_m 4 _v3)) _v5) 10 (_V 9 0x830282f282e041f141a14131411010d1026) (_C 4 0 (_C 8 2 (_C 3 2 (_V 9 0x20330431282f202e101a14131011010d1426) (_C 11 1 (_V 3 0x23401330103) (_V 7 0x142810340832041f010d04260802))) (_C 2 (-1) (_V 6 0x10330431082f0413010d0426) (_J 8 (_V 11 0x424b400eccd424003b2ddd70a8c6a12003a00f50440e6c7adad038b109cc50e20b143f03870800000e100db67c3810100) (_J 8 (_V 10 0x1092d003a8ddd70a8c3d411039b06a1200e3410c8d038b246c3b0e20b143f03870800000e100db67c3810100) (_V 11 0xc61a9c0ece79eec03ae06eeb80e8cad112039b4f3dd80e4442731438f2191a00e2c058a1f804880114240012106db3e03810800))))) (_V 11 0x1542400ec46a12003aeddd70a8c08381039b0d42400e440d424038d0432340e2c89a50438709e7bb0e180db67c3810100))) (_C 8 2 (_V 13 0x8f517e0e9d3e36003b08496800ebf775c2a327c6c00e7c3d411039b424b400e487adad038b2c50fc0e19292d0038447a8bf0e080db67c3810100) (_C 14 1 (_V 3 0x23101300115) (_V 12 0xd424003b1ddd70a8c3509003a00f50440e6c6a12003940350900e3445d1d038b2269410e1c279eec3860800000e100db67c3810100))))) (_J 36 (_Z 36 40) (_J 36 (_C 8 3 (_V 7 0x1027082e1424041f010d04260802) (_V 11 0x1a84800ebb775c2a30d42400e803d411039b0350900e3445d1d038b2269410e1c279eec3860800000e100db67c3810100)) (_J 36 (_Z 10 36) (_Z 11 36))))))))))))))) (_J 13 (_C 8 2 (_V 8 0xe2914283027071f010d07260a041802) (_V 12 0x1a84803a9253f7e0e9f775c2a30350900e803d411039b0350900e341e0b1038b2c50fc0e18a49680384129fbf0e080db67c3810100)) (_V 11 0xc6e1c00ea017a079d84a70455330e8d32455039b1a84800e3453ec1038bdd94ec0e1ab25a0038402f40f3b120844906c3810500)))) (_C 19 (-1) (_J 29 (_Z 12 29) (_J 29 (_Z 29 37) (_J 29 (_V 5 0x1280c270121011d0602) (_J 29 (_V 4 0x4280421011d0326) (_J 29 (_V 5 0x8270125011d010b0402) (_J 29 (_V 6 0x128042701250121011d0202) (_J 29 (_V 3 0x229011d0119) (_J 28 (_Z 12 28) (_J 28 (_Z 28 37) (_J 28 (_V 4 0x1280121011c060c) (_J 28 (_V 4 0x4280421011c0326) (_J 28 (_V 8 0x429012802250121021d011c0117020c) (_J 28 (_V 5 0x12801250121011c020c) (_J 28 (_V 4 0x429021d011c0117) (_C 11 1 (_V 9 0x42a0429012801250121021d011c01260203) (_J 8 (_V 3 0x22a01080102) (_J 8 (_C 11 2 (_V 3 0x22b01080103) (_C 10 (-5) (_C 19 (-3) (_J 9 (_V 8 0x502d14250c21281d141c010f14262009) (_J 9 (_C 11 4 (_V 3 0x22e01090103) (_C 2 3 (_J 13 (_Z 12 13) (_J 13 (_V 11 0x424b400ebd2361d83aeddd70a8c3d411039b06a1200e3410c8d038b2c50fc0e1c200000384246c3b0e080db67c3810100) (_J 13 (_V 11 0x424b400ebc104114e84ae0610e10e8dacc77039b1a84800e34757db038b013636e4121c0504b4004840208229d12085ffd643810700) (_V 11 0xc6e1c00ebc1e8d21384ae0455330e8d32455039b1a84800e3453ec1038bdd94ec0e1eb25a0038403d1a427120844906c3810500)))) (_J 13 (_Z 12 13) (_J 13 (_V 10 0x3186a703af06eeb80e8dea088039e05cbb30e3c2b444838d2191a00e2c058a1f80487e8dfb80e106db3e03810800) (_J 13 (_V 10 0x4fa9be704af75da380e8c208a908049e989c3d0e3cad112038d023aaba0122c5e2c178048712d830d812100748f1e04818800) (_V 10 0x289af9d412bfca8ca03a310bfca60127805b4661c48f2b44480e34125ba38048b307893a0121c9703b00048403bfe5e812040460280)))))) (_V 10 0x4f3dd83abddd70a8c3d411039b0350900e3c10c8d038b2c50fc0e248a120038409e7bb0e080db67c3810100))) (_J 9 (_V 14 0x45090004adfd21000eb3775c2a32284800e803d411039b8a12000e611424003967e90800e4c18c3c038f12d0cc0e994891143892c50fc0e1c0db67c3810100) (_J 9 (_J 13 (_Z 12 13) (_J 13 (_V 13 0x2125a0012b42d0fac3a3424b400e831c4dd039b01092d001262125a003962476300e37f5b99038b0154e87f122409007330487ec96800e10b2444c3810d00) (_J 13 (_V 10 0x3775c2a30350900e843d411039b0350900e3410c8d038b3ef0bb0e24b143f03872c76300e100db67c3810100) (_V 13 0x31b870012b456a7fc3a36370e00e8005fb5a9049b018dc38012631b870039648ec600e34064ce6d048b0b5363431224114fa27048702fb7fa0121156d21c3811900)))) (_V 10 0x4f3dd83abddd70a8c3d411039b0350900e3c10c8d038b2c50fc0e248a120038409e7bb0e080db67c3810100)))) (_C 8 0 (_V 13 0x4f8d800eb6125a003ace7f3760eaf775c2a327c6c00e7c3d411039b424b400e487adad038b2c50fc0e1d292d0038473f9bb0e080db67c3810100) (_C 14 0 (_V 3 0x22e012d0115) (_J 13 (_Z 12 13) (_J 13 (_C 10 (-4) (_V 13 0x18c353812bc246c3b004ae1bbae00e8c091b0ec04a001ea0880126c12361d80494c61a9c0e4dcfe6ec38d0206ef94122c16287e0048739e5640e11b6cf803812000) (_C 12 1 (_V 13 0x4f8d800ec2125a003afe7f3760eaf775c2a33717040e6d092d0039227c6c00e4119f5d038b2c50fc0e1c8a120038473f9bb0e080db67c3810100) (_V 12 0x2918503a81ea0880ec02e5d983abddd70a8c3d411039102cd0f0e3410c8d038b2c50fc0e1c5d411038405cbb30e080db67c3810100))) (_J 13 (_V 13 0xd42400eb9f785d83abddd70a8c0d42403a00f50440e6c1a84803940350900e341e0b1038b2c50fc0e1ca496803843ef0bb0e080db67c3810100) (_V 13 0x27c6c00ebb9fcdd83abddd70a8c27c6c03a00f50440e6c4f8d803940350900e34388f9038b2c50fc0e1c624b4038473f9bb0e080db67c3810100)))))))) (_V 10 0x3186a703a806eeb80e8d3cf76039e2b44480e6c42731438f2191a00e2c058a1f804880114240012106db3e03810800)))))))))))))))))) (_C 8 0 (_V 14 0x24763003aa01092d0012a63d45f83a7ddd70a8c9f1b0039f0f50440e6e125a00398424b400e587adad038b2c50fc0e19292d0038447a8bf0e080db67c3810100) (_C 14 0 (_V 3 0x22b012a0115) (_V 14 0x1c1dd883ab4273140ea5cfe6ec3a801bbae0e8c91b0ec3a01ea0880e6c84e628398109cc50e58e0eec43943d6d680e2d6287e0387209cc50e101b6cf83810200)))))) (_C 14 0 (_V 6 0x4280221011f0215010f0126) (_V 12 0x11424003a8ddd70a8c4509003a00f50440e6c8a12003941142400e3c55d1d038b2269410e1c279eec3860350900e140db67c3810100))))) 37 ⟨⟨⟨⟨⟨bad,⟨f10,f11.1⟩⟩,⟨f11.2,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨f21,⟨f22,f26⟩⟩,⟨⟨f3.1,f3.2⟩,⟨f31.1,f31.2⟩⟩⟩,⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f4.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f4.2,⟨f42,f43⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨f8,⟨f9,f97⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJX {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 32 (_B 9 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_B 8 (_L m) (_L t))))) (_B 14 (_B 11 (_B 10 (_L (ucQ 2 τ)) (_L ((a+y+ρ-2*τ)/2))) (_B 12 (_L (τ/2)) (_B 13 (_L (a/2)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (t/2)) (_L (0:ℤ))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L (if (1:ℤ) ≤ a then (1:ℤ) else 0))))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217232 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 2262144 _v4)) (_m 274996 _v5)) (_m 2255169 _v3)) (_m 2904316 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_m 283376 _v18)) (_n 0))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_6) (_L (_p (_s (_m 2 _v11) _v3))))) (_B 6 (_B 5 (_L _cqfbf_7) (_L _cqfbf_39)) (_B 7 (_L (_p _v4)) (_B 8 (_L _cqfbf_14) (_L (_p _v9)))))) (_B 14 (_B 11 (_B 10 (_L _cqfbf_8) (_L _cqfbf_9)) (_B 12 (_L (_p _v5)) (_B 13 (_L _cqfbf_0) (_L _cqfbf_3)))) (_B 16 (_B 15 (_L _cqfbf_33) (_L _cqfbf_51)) (_B 17 (_L _cqfbf_34) (_B 18 (_L (_p (_s (_n 1) _v18))) (_L _cqfbf_10)))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L _cqfbf_11) (_L _cqfbf_17)) (_B 22 (_L _cqfbf_25) (_L (_p _v1)))) (_B 25 (_B 24 (_L _cqfbf_1) (_L _cqfbf_4)) (_B 26 (_L _cqfbf_2) (_B 27 (_L _cqfbf_5) (_L (_p _v0)))))) (_B 33 (_B 30 (_B 29 (_L (_p _v6)) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0)))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))))))) (_J 16 (_J 13 (_V 11 0xddd70a703d41103980452f00e743d41103900432340e7889a50438d2c50fc0e200d42403872284800e180db67c3810100) (_J 14 (_Z 13 14) (_J 14 (_C 11 0 (_V 3 0x21f010d0103) (_C 14 0 (_V 6 0x420011b01190215011e0106) (_V 13 0x8a12000e83775c29c2284800e683d41103984509000e50114bc039d31d4c40e409adad038c2269410e24279eec3880350900e1c0db67c3810100))) (_J 14 (_V 11 0xddd70a703d41103980452f00e742ffed03900350900e384a7efc38d0432340e30b143f03882c76300e180db67c3810100) (_V 11 0xddd70a7027c6c039b0f50440e5c114bc039d0350900e391ea2fc38d0432340e30b143f03882284800e180db67c3810100))))) (_J 13 (_C 8 0 (_V 5 0x22001190110010b0106) (_J 15 (_Z 13 15) (_C 14 0 (_V 3 0x22101200115) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) 2 (_V 13 0x2700ec012881c0ba8004a10b43eb0e700702ea0049ac713740e5c0e05d4004943836300e45292d0038f05a5d64d1235e31e7038b02401ccc1220b2444c3810d00) (_C 10 1 (_V 14 0x1cc3c003a38a12000e87775c29c2284800e683d41103974509000e50114bc03917e75410e344b433038b2c50fc0e2018c3c03873987800e140db67c3810100) (_V 12 0x2125a003a30b43eb0e731c4dd03973836300e449f1b0038f78d7e40e7c0555193448d02401ccc12200702ea00486424b400e10b2444c3810d00)))))) (_J 14 (_Z 13 14) (_J 14 (_C 11 0 (_V 3 0x220010d0103) (_C 12 0 (_C 14 0 (_V 6 0x422011902150110011f0106) (_C 2 0 (_V 14 0xac0e4504a3045090001288113b70404a106eeb80e700450900049a02a1f028125c08a1200049402276e0812488a5e003910135b5a01230058a1f804883cedc10e1c6db3e03810800) (_C 11 1 (_V 14 0x84e6283a4424b400e8da848003a2ddd70a706a120039a0f50440e5cd424003940452f00e447adad038c2c50fc0e24200000386109cc50e0c0db67c3810100) (_J 10 (_V 3 0x224010a0102) (_J 10 (_V 14 0x22848003a24509000e87775c29c2284800e68c753103974509000e508a12003920452f00e449adad038c09e7bb0e28b143f03890350900e1c0db67c3810100) (_V 11 0xc61a9c0e8c1bbae039c7a82200e5c8a5e0039e4f3dd80e4086468038c016287e012284273143870114240012186db3e03810800)))))) (_C 8 2 (_C 8 1 (_V 7 0x2230221011901160113011f0106) (_C 2 0 (_V 7 0x1424082210200419010e041f0802) (_J 10 (_C 11 1 (_V 14 0x84e6283a5424b400e9059a1e03a31ea0880e87775c29c0b343c0e683d41103930452f00e443d99c038c2c50fc0e245d4110386109cc50e0c0db67c3810100) (_V 3 0x225010a0102)) (_J 10 (_C 11 2 (_V 3 0x225010a0103) (_V 14 0x4f3dd83a5041c080e887a82203a1ddd70a700838103990f50440e4c114bc03910350900e380890c038c2c50fc0e245d411038609e7bb0e080db67c3810100)) (_V 13 0xc61a9c0e915a22403a2f504400e841bbae039c2b44480e65ea08803932297800e4426caa039f016287e01228427314387013f684812186db3e03810800))))) (_C 14 1 (_V 3 0x22301220115) (_V 13 0x3509000e8f775c29c0d42400e683d41103971a84800e50114bc03910350900e3845d1d038c2269410e24279eec3880800000e180db67c3810100))))) (_J 14 (_C 11 0 (_V 3 0x220010d0103) (_V 12 0x94fdf83a0ddd70a703d41103970452f00e780d42403900350900e3810c8d038c2c50fc0e20b1d8c0386129fbf0e080db67c3810100)) (_V 11 0xddd70a703d41103970452f00e7827c6c03900350900e391ea2fc38d0432340e30b143f03882284800e180db67c3810100)))))) 29 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f110.1,f110.2⟩⟩,⟨⟨f113.1,f113.2⟩,⟨f13,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨f16,f17⟩,⟨f19.1,⟨f19.2,f20⟩⟩⟩,⟨⟨f21,f22⟩,⟨f26,⟨f27,f3.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f3.2,f36.1⟩,⟨f36.2,f4.1⟩⟩,⟨⟨f4.2,f5⟩,⟨f6.1,⟨f6.2,f7⟩⟩⟩⟩,⟨⟨⟨f9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJY {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 30 (_B 7 (_B 3 (_B 1 (_L a) (_B 2 (_L (a%2)) (_L ρ))) (_B 5 (_B 4 (_L τ) (_L H)) (_B 6 (_L y) (_L i)))) (_B 11 (_B 9 (_B 8 (_L m) (_L t)) (_B 10 (_L (ucQ 2 τ)) (_L ((a+y+ρ-2*τ)/2)))) (_B 13 (_B 12 (_L (τ/2)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (t/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 217232 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 2262144 _v4)) (_m 274996 _v5)) (_m 2255169 _v3)) (_m 2904316 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 3936928))))) (_B 2 (_L (_p _v7)) (_L _cqfbf_9))) (_B 5 (_B 4 (_L _cqfbf_6) (_L _cqfbf_12)) (_B 6 (_L _cqfbf_7) (_L _cqfbf_39)))) (_B 10 (_B 8 (_L (_p _v4)) (_B 9 (_L _cqfbf_35) (_L (_p _v9)))) (_B 12 (_B 11 (_L _cqfbf_8) (_L (_p _v5))) (_B 13 (_L _cqfbf_0) (_L _cqfbf_3))))) (_B 21 (_B 17 (_B 15 (_L (_p (_s _v0 (_n 1)))) (_B 16 (_L (_p (_g (_s _v0 (_n 1))))) (_L _cqfbf_17))) (_B 19 (_B 18 (_L _cqfbf_25) (_L (_p _v1))) (_B 20 (_L _cqfbf_1) (_L _cqfbf_2)))) (_B 25 (_B 23 (_B 22 (_L _cqfbf_5) (_L (_p _v6))) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 8 0 (_V 5 0x2170114010e010b0107) (_J 13 (_V 11 0x4509000e5f775c2962284800e543d41103932284800e3c9adad03982269410e34b143f03890350900e200db67c3810100) (_C 11 0 (_V 3 0x219010d0104) (_C 14 0 (_V 3 0x21a01170111) (_C 10 (-1) (_C 2 1 (_V 5 0x141c1019080f01080803) (_J 2 (_V 12 0x1092d0039c8a12000e6b775c2962284800e543d41103934509000e4020000038f26b6b40e30b143f038a109cc50e080db67c3810100) (_J 2 (_V 12 0x228480039addd70a588a12003950f50440e4d1424003902284800e3c9adad038c2c50fc0e280d424038809e7bb0e080db67c3810100) (_V 10 0x3186a7039c06eeb80e59ea08803934f3dd80e3886468038c109cc50e2004509000487016287e012086db3e03810800)))) (_V 14 0x2125a0039b8a12000e6a3d45f8399ddd70a588a12003950f50440e4d1424003904a4b400e3da407d038c2c50fc0e25092d0038547a8bf0e0c0db67c3810100)))))) 23 ⟨⟨⟨⟨bad,⟨f10,f104⟩⟩,⟨⟨f11.1,f11.2⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨f22.1,⟨f22.2,f25.1⟩⟩,⟨⟨f25.2,f4.1⟩,⟨f4.2,f6.1⟩⟩⟩,⟨⟨⟨f6.2,f9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f37 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 exact _go 32 (_B 10 (_B 5 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_B 4 (_L τ) (_L H)))) (_B 7 (_B 6 (_L y) (_L i)) (_B 8 (_L m) (_B 9 (_L t) (_L (ucQ 2 τ)))))) (_B 15 (_B 12 (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2))) (_B 13 (_L (a/2)) (_B 14 (_L (ρ/2)) (_L (t/2))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L ((a+y+ρ-2*τ+t)/2)) (_B 19 (_L (0:ℤ)) (_L ((a+y+ρ-2*τ+t)/4))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217232 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 2262144 _v4)) (_m 274996 _v5)) (_m 2255169 _v3)) (_m 2904316 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 0))))) (_B 2 (_L (_p _v7)) (_L _cqfbf_6))) (_B 4 (_L _cqfbf_12) (_B 5 (_L _cqfbf_15) (_L _cqfbf_16)))) (_B 9 (_B 7 (_L (_p _v4)) (_B 8 (_L _cqfbf_14) (_L (_p _v9)))) (_B 11 (_B 10 (_L _cqfbf_8) (_L _cqfbf_9)) (_B 12 (_L _cqfbf_19) (_L (_p _v5)))))) (_B 19 (_B 16 (_B 14 (_L _cqfbf_0) (_B 15 (_L _cqfbf_36) (_L _cqfbf_37))) (_B 17 (_L _cqfbf_46) (_B 18 (_L _cqfbf_10) (_L _cqfbf_11)))) (_B 22 (_B 20 (_L _cqfbf_38) (_B 21 (_L _cqfbf_7) (_L _cqfbf_49))) (_B 24 (_B 23 (_L _cqfbf_17) (_L _cqfbf_25)) (_B 25 (_L _cqfbf_23) (_L _cqfbf_24)))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_p (_s _v17 (_m 2 _v19)))) (_B 28 (_L _cqfbf_40) (_L (_p _v1)))) (_B 30 (_L _cqfbf_1) (_B 31 (_L _cqfbf_4) (_L _cqfbf_2)))) (_B 35 (_B 33 (_L _cqfbf_5) (_B 34 (_L (_p _v0)) (_L (_p _v3)))) (_B 37 (_B 36 (_L (_p _v6)) (_L _cqfbf_50)) (_B 38 (_L _0) (_L _0))))) (_B 45 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0)))) (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))))))) (_C 5 0 (_J 15 (_C 0 0 (_E (_s (_a _v8 (_m 4 _v3)) _v5) 0 (_V 11 0x44d2820e9d60637c3a643fae10e941bbae03a32269410e7dea088039e016287e012206a120038701368d4112186db3e03810800) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_C 10 (-1) (_C 2 0 (_V 10 0xac0e4504aa018dcc2812988646803a506eeb80e8dea088039e016287e01220f3b7043870114240012186db3e03810800) (_C 3 1 (_V 10 0xf3b7043ab424b400ea810c8d03a5ddd70a8c2cd0f03a10f50440e78b143f03882284800e180db67c3810100) (_C 10 (-2) (_C 3 2 (_V 6 0x22d022c012a01210115010c) (_C 11 1 (_V 3 0x12d022e0103) (_J 10 (_V 3 0x22e010a0102) (_J 10 (_C 11 2 (_V 3 0x22f010a0103) (_C 2 2 (_V 5 0x8261430102f01070802) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 26 (_V 11 0x21398a0ec4084968004b0322e650e941bbae03a36a3ea50e8442731439f7a82200e78058a1f804890124c0c512186db3e03810800) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 11 3 (_V 11 0x21398a0ecd092d003b00432340e97775c2a30b343c0e843d411039e2c50fc0e248a1200386109cc50e0c0db67c3810100) (_J 11 (_V 3 0x233010b0102) (_J 11 (_V 10 0x3d41103a60432340e97775c2a30f50440e78279eec38b2c50fc0e240d42403872284800e180db67c3810100) (_V 10 0x4f3dd83b30432340e97775c2a30f50440e74b143f038b0350900e1c8a120038609e7bb0e080db67c3810100)))) (_V 11 0x8469db0e99a848003b213cf760ec45ea7943a506eeb80e8c279eec3a07a82200e78058a1f80489010a3c4512186db3e03810800))))) (_V 10 0x4f3dd83ae0432340e97775c2a30f50440e74b143f038a0350900e1c8a120038609e7bb0e080db67c3810100))))) (_V 11 0x8496800eb11ea2fc3ab3717040e9919f5d03a5ddd70a8c3d411039e424b400e50b143f03882284800e180db67c3810100)))) (_V 11 0x560722812a40e1bde304a603367f9412946eeb803a301ea088012780ac0e450494058a1f8012211ea2fc387045090001219b6cf803812000)) (_V 11 0x2125a0012a23d45f83a7020060df129807b10b844a506eeb80e8d1ea2fc3a07a82200e78058a1f80488cc7b410e186db3e03810800))) (_C 8 0 (_V 5 0x2270126011f010c0106) (_C 14 0 (_V 3 0x22801270117) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 12 0x1f33f003a98a12000ea23910d03a5ddd70a8c8a12003a00f50440e751424003962284800e3c89a50438909e7bb0e200db67c3810100) (_J 19 (_J 36 (_V 12 0xd424003a80432340e9489a5043a4ddd70a8c3509003a00f50440e746a12003960350900e4cb143f03880800000e180db67c3810100) (_J 36 (_C 11 1 (_V 3 0x22a01240103) (_J 10 (_V 3 0x22a010a0102) (_J 10 (_C 11 2 (_V 3 0x22b010a0103) (_V 13 0x3509000ea04f3dd83ab0432340e97775c2a30d42400e803d411039d1a84800e580d42403932c50fc0e2420000038609e7bb0e080db67c3810100)) (_V 10 0x4f3dd83aa0432340e97775c2a30f50440e74b143f038a0350900e1c8a120038609e7bb0e080db67c3810100)))) (_J 36 (_V 3 0x22801240116) (_J 36 (_C 14 1 (_V 3 0x22a01240117) (_V 12 0xd424003aa0432340e97775c2a30d42400e803d411039d1a84800e580d42403932269410e24279eec3880800000e180db67c3810100)) (_J 36 (_C 8 2 (_C 12 0 (_V 13 0x4509000eae2848003a826b6b40e97775c2a32284800e80c7531039d4509000e588a12003912269410e24279eec3880350900e1c0db67c3810100) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-2) (_C 0 2 (_V 13 0x1ea0880eae2848003a831d4c40eb49adad03a5ddd70a8c8a12003a04509000e583d41103922269410e24279eec3880350900e1c0db67c3810100) (_C 17 (-1) (_J 10 (_V 8 0x2828282e0d2d14191416010f110c200a) (_J 10 (_V 12 0x15424003a80432340e942000003a4ddd70a8c5509003a00f50440e74aa12003960350900e4c279eec38a2c50fc0e240db67c3810100) (_V 13 0x367a84812a00630d4e04ae3708a80e946eeb803a376dcc40e8007a8220049dc61a9c0e6406cf5090496058a1f801229cfe6ec38703d9b33c1219b6cf803812000))) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 12 (_V 6 0x82f142d142c041f0113140c) (_C 2 0 (_V 7 0x82a1030042d042c041f01130c0c) (_V 13 0x7077620ea1cfe6ec3b021398a0eb8f5b5a03a501bbae0e8c91b0ec3a01ea0880e74427314398383bb10e596287e0389209cc50e181b6cf83810200))))) (_C 10 (-1) (_V 3 0x22d012c0115) (_C 17 0 (_V 6 0x228022e022d011901160114) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 7 (_V 12 0x663da084a82269410ebcccc8443a52000000e900ddd703a35509000e80f5044039dcc7b410e58350900393b143f00e2036d9f03810400) (_V 13 0x198f68212a11ea2fc3af02125a0012b4ccc8443a501292d0012900ddd703a38a12000e80f5044039dcc7b410e580424b400494b143f00e2036d9f03810400)))))) (_V 11 0x2a84800ea810c8d03a50800000e93775c2a31542400e803d411039d0350900e4c89a50438909e7bb0e200db67c3810100)) (_J 36 (_C 14 1 (_V 5 0x42a0124011f02170106) (_V 12 0xd424003aa0432340e97775c2a30d42400e803d411039d1a84800e580d42403932269410e24279eec3880800000e180db67c3810100)) (_J 36 (_J 10 (_V 12 0x1a848003a81eb6b40e95092d003a4ddd70a8c6a12003a00f50440e74d42400396109cc50e28b143f03890800000e180db67c3810100) (_J 10 (_C 11 2 (_V 3 0x22a010a0103) (_V 13 0x13cf760ea8d424003a80432340e97775c2a30d42400e803d411039d1a84800e580d42403932c50fc0e2420000038609e7bb0e080db67c3810100)) (_V 11 0x9e7bb00e9dc33de03a5c61a9c0e901bbae03a34f3dd80e81ea088039d016287e01228427314387c4e6280e186db3e03810800))) (_J 36 (_V 10 0x1092d003a4ddd70a8c3d411039d06a1200e4c59493038c07e4c10e2491b0ec3880800000e180db67c3810100) (_J 36 (_Z 12 36) (_Z 13 36)))))))))) (_J 19 (_C 12 1 (_V 13 0x524b400eaac763003a83a9a140e97775c2a3129fbf0e88b1d8c03a03875e40e7563b1803960350900e4ca496803912c50fc0e200db67c3810100) (_V 11 0x6a12000eab88f9003a50ddd700e8effed0039d2269410e4cd42400392129fbf0e3c0b143f00488028f83c31218db67c03811000)) (_V 12 0x9f1b003a81eb6b40e97775c2a347a8bf0e8827c6c03a00f50440e744f8d803960350900e4cb143f03881892d00e180db67c3810100))))))) (_C 0 0 (_E (_s (_a _v8 (_m 4 _v3)) _v5) 0 (_V 11 0x44d2820e9d60637c3a643fae10e941bbae03a32269410e7dea088039e016287e012206a120038701368d4112186db3e03810800) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_C 10 (-1) (_C 2 0 (_V 10 0xac0e4504aa018dcc2812988646803a506eeb80e8dea088039e016287e01220f3b7043870114240012186db3e03810800) (_C 3 1 (_V 10 0xf3b7043ab424b400ea810c8d03a5ddd70a8c2cd0f03a10f50440e78b143f03882284800e180db67c3810100) (_C 10 (-2) (_C 3 2 (_V 6 0x22d022c012a01210115010c) (_C 11 1 (_V 3 0x12d022e0103) (_J 10 (_V 3 0x22e010a0102) (_J 10 (_C 11 2 (_V 3 0x22f010a0103) (_C 2 2 (_V 5 0x8261430102f01070802) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 26 (_V 11 0x21398a0ec4084968004b0322e650e941bbae03a36a3ea50e8442731439f7a82200e78058a1f804890124c0c512186db3e03810800) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 11 3 (_V 11 0x21398a0ecd092d003b00432340e97775c2a30b343c0e843d411039e2c50fc0e248a1200386109cc50e0c0db67c3810100) (_J 11 (_V 3 0x233010b0102) (_J 11 (_V 10 0x3d41103a60432340e97775c2a30f50440e78279eec38b2c50fc0e240d42403872284800e180db67c3810100) (_V 10 0x4f3dd83b30432340e97775c2a30f50440e74b143f038b0350900e1c8a120038609e7bb0e080db67c3810100)))) (_V 11 0x8469db0e99a848003b213cf760ec45ea7943a506eeb80e8c279eec3a07a82200e78058a1f80489010a3c4512186db3e03810800))))) (_V 10 0x4f3dd83ae0432340e97775c2a30f50440e74b143f038a0350900e1c8a120038609e7bb0e080db67c3810100))))) (_V 11 0x8496800eb11ea2fc3ab3717040e9919f5d03a5ddd70a8c3d411039e424b400e50b143f03882284800e180db67c3810100)))) (_V 11 0x560722812a40e1bde304a603367f9412946eeb803a301ea088012780ac0e450494058a1f8012211ea2fc387045090001219b6cf803812000)) (_V 11 0x2125a0012a23d45f83a7020060df129807b10b844a506eeb80e8d1ea2fc3a07a82200e78058a1f80488cc7b410e186db3e03810800))) (_C 8 0 (_V 5 0x2270126011f010c0106) (_J 16 (_V 11 0x1a84800e9c45d1d03a5ddd70a8c3509003a00f50440e7489a5043900350900e3cb143f03880800000e180db67c3810100) (_J 16 (_C 14 0 (_V 3 0x22801270117) (_C 0 1 (_V 12 0x8a12003a98a12000ea09adad03a5ddd70a8c8a12003a00f50440e751424003960350900e4089a50438909e7bb0e200db67c3810100) (_C 12 0 (_V 4 0x22a0129011d0111) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 2 0x42b0110) (_J 36 (_V 12 0xd424003a81174740e9489a5043a4ddd70a8c3509003a00f50440e746a12003960350900e3cb143f03880800000e180db67c3810100) (_J 36 (_C 11 1 (_V 3 0x22c01240103) (_J 10 (_V 3 0x22c010a0102) (_J 10 (_C 11 2 (_V 3 0x22d010a0103) (_V 13 0x3509000ea04f3dd83ad1174740e97775c2a30d42400e803d411039d1a84800e580d424038f2c50fc0e2420000038609e7bb0e080db67c3810100)) (_V 10 0x4f3dd83ac0432340e97775c2a30f50440e740d42403902c50fc0e288a120038609e7bb0e080db67c3810100)))) (_J 36 (_V 3 0x22801240116) (_J 36 (_C 12 2 (_V 12 0x4000003ac1974740e94aa12003a4ddd70a8c5509003a01750440e742000003910350900e3c89a50438909e7bb0e200db67c3810100) (_V 11 0x1a84800eb010c8d03a5ddd70a8c08381039d0d42400e480d424038f2269410e24279eec3881542400e180db67c3810100)) (_J 36 (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-2) (_C 0 2 (_V 13 0x1ea0880eaa2848003a831d4c40eb49adad03a5ddd70a8c8a12003a04509000e583d41103920350900e4089a50438909e7bb0e200db67c3810100) (_C 17 (-1) (_J 10 (_V 8 0x2828282e0c2d141914160110140c200a) (_J 10 (_V 12 0x15424003a81174740e942000003a4ddd70a8c5509003a00f50440e74aa12003960350900e3c279eec38a2c50fc0e240db67c3810100) (_V 13 0x367a84812a00630d4e04ae3708a80e946eeb803a376dcc40e8007a8220049dc61a9c0e6406cf509049673f9bb0e4016287e0048a03d9b33c1219b6cf803812000))) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 12 (_V 6 0x82f142d142c041f010f100c) (_C 2 0 (_V 10 0x280a9143b0246c3b0eb4d1b0ec3ac01bbae0e8c7a822039d1142400e3cb01f4c38c58a1f80e241b6cf83810200) (_V 13 0x7077620ea1cfe6ec3b021398a0eb8f5b5a03a501bbae0e8c91b0ec3a01ea0880e74427314398383bb10e596287e0389209cc50e181b6cf83810200))))) (_C 12 1 (_C 10 (-1) (_V 3 0x22e012c0115) (_C 17 0 (_V 6 0x228022f022e011901160114) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 7 (_V 13 0x198f68212a089a5043b04000000eb620ec443a503775c0e8d5424003a05d41100e7731ed043962000000e4435090038fb143f00e2036d9f03810400) (_V 14 0x663da084a847a8bf0ec0084968004ae02525a0012b405717c444a503775c0e8e2848003a001666e10127731ed0439601092d00125004a4b400491b143f00e2036d9f03810400)))) (_V 5 0x22d0124011c0112010c))) (_J 36 (_C 8 2 (_V 4 0x22c0124011f0106) (_C 14 1 (_V 3 0x22d012c0117) (_V 12 0xd424003ad1174740e97775c2a30d42400e803d411039d1a84800e580d424038f2269410e24279eec3880800000e180db67c3810100))) (_J 36 (_J 10 (_V 13 0x1ea0880ea8b343c03a80f66700e95092d003a4ddd70a8c2cd0f03a01668780e583d4110392109cc50e28b143f03891750440e180db67c3810100) (_J 10 (_C 11 2 (_V 3 0x22c010a0103) (_V 13 0x3509000ea04f3dd83ac1174740e97775c2a30d42400e803d411039d1a84800e580d424038f2c50fc0e2420000038609e7bb0e080db67c3810100)) (_V 11 0x9e7bb00ea88646803a5c61a9c0e901bbae03a32b44480e753cf760392109cc50e40058a1f8048a0114240012186db3e03810800))) (_J 36 (_V 10 0x10c8d03a5424b400e93775c2a30f50440e741a848038f07e4c10e2491b0ec3880800000e180db67c3810100) (_J 36 (_Z 12 36) (_Z 13 36)))))))))))))) (_J 16 (_C 12 0 (_V 4 0x228012601110110) (_C 14 0 (_V 3 0x22901270117) (_J 36 (_V 12 0xd424003a91174740e9489a5043a4ddd70a8c3509003a01a84800e583d41103900350900e3cb143f03880800000e180db67c3810100) (_J 36 (_C 11 1 (_V 3 0x22a01240103) (_V 13 0x13cf760ea8d424003a91174740e97775c2a30d42400e806a12003960f50440e400d424038f2c50fc0e2420000038609e7bb0e080db67c3810100)) (_J 36 (_V 3 0x22901240116) (_J 36 (_V 11 0x1174740e946a12003a4ddd70a8c3509003a00f50440e400d424038f2269410e24279eec3880800000e180db67c3810100) (_J 36 (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 12 0x1000003aa4509000ea455d1d03a5ddd70a8c4509003a02284800e583d41103900450900e3c89a50438909e7bb0e200db67c3810100) (_C 0 2 (_V 12 0x8a12003ab8a12000ea49adad03a5ddd70a8c8a12003a04509000e583d41103902269410e24279eec3880350900e1c0db67c3810100) (_C 12 1 (_V 4 0x12b022c01110110) (_V 5 0x22c0124011c0112010c)))) (_J 36 (_C 12 2 (_V 5 0x22a0125012401110110) (_V 11 0x1a84800ea810c8d03a5ddd70a8c350900392020e040e400d424038f2269410e24279eec3881542400e180db67c3810100)) (_J 36 (_V 12 0x91b0ec04a9b3428c0e97186a703a406eeb80e8e46c3b03a0012361d81259ea0880390109cc50e3c058a1f804894000000e186db3e03810800) (_J 36 (_V 10 0x10c8d03a5424b400e93775c2a30f50440e401a848038f07e4c10e2491b0ec3880800000e180db67c3810100) (_J 36 (_Z 12 36) (_Z 13 36)))))))))))) (_V 10 0x10c8d03a5ddd70a8c3d411039d424b400e401a848038f07e4c10e2491b0ec3880800000e180db67c3810100))))))) (_C 8 0 (_V 5 0x22601250121011f0106) (_J 14 (_C 14 0 (_V 3 0x22701260117) (_J 19 (_V 12 0xd424003a7ddd70a8c3509003a00f50440e746a12003960350900e4c89a50438e0432340e34b143f03880800000e180db67c3810100) (_J 19 (_C 12 1 (_C 19 0 (_V 14 0x39878003a9fd21000e9c4b43303a5ddd70a8c8a12003a00f50440e75cc3c0039b3987800e65fa42003967e75410e38b143f03880630f00e1c0db67c3810100) (_C 13 (-1) (_C 0 2 (_V 5 0x82b282a082201071405) (_C 10 1 (_V 6 0x282c0c2b14251415200e0107) (_V 12 0x2125a003ac4f8d800ea3775c2a347a8bf0e88dc5c1039d424b400e509f1b00391467d740e34b143f03882284800e180db67c3810100))) (_V 12 0x2125a003aa1668780e9b775c2a30b343c0e803d411039e3cedc10e383d99c038d2c50fc0e205d4110386424b400e100db67c3810100))) (_C 8 2 (_V 7 0x22902280125011f011c01120106) (_C 14 1 (_V 3 0x22a01290117) (_C 2 (-3) (_C 13 (-2) (_C 12 3 (_V 6 0x142b102d0822081d08110107) (_V 11 0x6a1200eb7775c2a3129fbf0e882ffed039d0350900e4c0d42403920e23e40e34b143f03882c76300e180db67c3810100)) (_V 3 0x22c012b0104)) (_V 13 0x424b400eacb343c03aa1ea0880ea3775c2a30b343c0e8059a1e03960f50440e48f3b70438e0f66700e34b143f03881750440e180db67c3810100))))) (_C 13 (-1) (_C 10 1 (_V 7 0x1029182808250815080e01070c05) (_V 11 0x8496800ea41154cc3a301664bbb128932455039d424b400e503509003939991840e377653b0388ac96800e1844906c3810500)) (_V 12 0x2125a003a81668780e9b775c2a30b343c0e803d411039e3cedc10e383d99c038d2c50fc0e205d4110386424b400e100db67c3810100))))) (_Z 14 37)))) 37 ⟨⟨⟨⟨⟨bad,⟨f10,f11.1⟩⟩,⟨f11.2,⟨f12.1,f12.2⟩⟩⟩,⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩⟩,⟨⟨⟨f19.2,⟨f20,f22⟩⟩,⟨f24,⟨f3.1,f3.2⟩⟩⟩,⟨⟨f31,⟨f33.1,f33.2⟩⟩,⟨⟨f34.1,f34.2⟩,⟨f35.1,f35.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f37.1,⟨f37.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f97⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uBYg {j:ℕ} (lev:2≤j) :
 uAC6 ⟨217232,2262144,0,-274996,-2255169,2904316,0⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJV s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJW s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJX s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJY s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJZ s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeLater70

section ProofsBetaTapeFirst70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJK {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f25 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f27 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 30 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L t) (_L (ucQ 2 τ))) (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (ρ/2))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L φ)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319071 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1447432 _v4)) (_m 138968 _v5)) (_m 1440824 _v3)) (_m 1440824 _v9)) (_m 411664 _v16)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 6291243))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_9) (_L _cqfbf_6))) (_B 6 (_B 5 (_L _cqfbf_12) (_L _cqfbf_15)) (_B 7 (_L _cqfbf_16) (_B 8 (_L _cqfbf_13) (_L _cqfbf_28))))) (_B 14 (_B 11 (_B 10 (_L (_p _v9)) (_L _cqfbf_8)) (_B 12 (_L (_p _v5)) (_B 13 (_L _cqfbf_0) (_L _cqfbf_3)))) (_B 16 (_B 15 (_L (_al (_p (_s _v3 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_n 13))))) (_L _cqfbf_29)) (_B 17 (_L _cqfbf_7) (_B 18 (_L _cqfbf_26) (_L _cqfbf_20)))))) (_B 29 (_B 24 (_B 21 (_B 20 (_L _cqfbf_21) (_L _cqfbf_22)) (_B 22 (_L (_p _v1)) (_B 23 (_L _cqfbf_1) (_L _cqfbf_27)))) (_B 26 (_B 25 (_L _cqfbf_4) (_L _cqfbf_2)) (_B 27 (_L _cqfbf_5) (_B 28 (_L (_p _v0)) (_L (_p _v6)))))) (_B 34 (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0)))) (_B 36 (_B 35 (_L _0) (_L _0)) (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))))))) (_C 13 (-1) (_C 10 (-1) (_J 13 (_V 6 0x281e0c1b1411200d140b0108) (_J 15 (_Z 13 15) (_J 15 (_V 13 0xcfba80e78cfba8039dddd70a703d41103960648100e4c19f750391067dd40e3c2272b039f15fc380e2858582038719f7500e180db67c3810100) (_V 13 0x33a00a79baee6039dddd70a703d41103960648100e4c67402910585820e3c08e2a039f15fc380e24087b60388375dcc0e180db67c3810100)))) (_J 13 (_J 14 (_Z 13 14) (_V 12 0xfb428039e0455330e713245503961f68500e484b60c038e14ce180e7ceeb26038d6ded180e240fb69c3886e6e280e1c44906c3810500)) (_J 15 (_Z 13 15) (_J 15 (_V 12 0x30afb6039d0610e10e71acc7703962bf8700e4c9bcbe038f0ed7e80e7dcbca4038a26f2f80e266a68e0387615f6c0e185ffd643810700) (_V 13 0xc90200e796e57e039dddd70a703d41103960648100e4816160838f0661e00e3410a4e038c15fc380e24054a703882dcafc0e180db67c3810100))))) (_J 13 (_V 12 0x30afb6039dddd70a705e8ad039b0f50440e601920403933cef300e34087b6038b15fc380e24585820387615f6c0e140db67c3810100) (_J 20 (_Z 13 20) (_J 20 (_V 5 0x11b01190214011e0107) (_J 20 (_V 5 0x21d011b0114060d0105) (_J 20 (_V 5 0x81d041b0114031e0405) (_J 20 (_V 13 0xc2bed80e77775c29c1f409a0e6c1e77983990f50440e603cef303940648100e4c15fc3838c15fc380e2476cfb8387615f6c0e140db67c3810100) (_J 20 (_V 8 0x41d031b01190214011e040d01070205) (_J 20 (_V 12 0x2173ea039dddd70a7021ed8039806d4e40e5879de603940648100e4c71630038c15fc380e2458582038742e7d40e140db67c3810100) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-2) (_C 3 1 (_V 12 0xf3bcc03a0c2bed80e77775c29c17a2b40e6c3d41103980648100e4c087b6039e15fc380e24585820387615f6c0e140db67c3810100) (_J 23 (_Z 13 23) (_J 23 (_V 5 0x11b01190217011e0107) (_J 23 (_V 4 0x80200c1b14170108) (_J 23 (_V 5 0x8200c1b05170f1e0108) (_J 23 (_V 6 0x820011b01190217010c0107) (_J 23 (_V 7 0x3020161b0a1914170a1e01080a07) (_J 23 (_Z 23 31) (_J 23 (_C 10 (-2) (_C 2 0 (_J 15 (_Z 13 15) (_J 15 (_V 12 0x67dd403a2198bc80e87775c29c0648100e5c3d41103960cc5e40e5019f75038f089cac0e7857f0e038a1616080e1c0db67c3810100) (_V 12 0x16160803a238bc300e87775c29c0648100e5c3d41103961c5e180e5016160838f1834e00e7857f0e038a04de5f0e200db67c3810100))) (_J 15 (_Z 13 15) (_J 15 (_V 11 0x1920400e8b775c29c09946b0e6019204039705bbd90e580d316c38f0429380e3057f0e038a1616080e1c0db67c3810100) (_V 11 0x1920400e8b775c29c0f50440e6019204039702420d0e3c10a4e038c15fc380e280429383880d0dd40e1c0db67c3810100)))) (_C 4 (-1) (_C 8 0 (_V 13 0x9379700e8f0afb603a185cfa80e83775c29c49bcb80e643d41103980648100e4d857db03901583dc0e3057f0e03895fd2c00e1c0db67c3810100) (_V 14 0x9bcbe03a31a62d80e866f2f8039dddd70a704de5f039a0648100e5c3d41103960d316c0e4093508038c15fc380e280a72303874de5f00e140db67c3810100)) (_V 13 0x1616080e890557403a110f6c00e81d363a039dddd70a701920403970f50440e5882aba039024d4200e3057f0e03893a6c740e140db67c3810100))) (_C 16 0 (_V 13 0x9583d00e857b72c03a026f2f80e77775c29c26f2f80e653797c03970f50440e5893508038c15fc380e24f4240038713797c0e140db67c3810100) (_C 10 (-2) (_C 2 0 (_J 15 (_Z 13 15) (_J 15 (_V 13 0x6706300e8d196d203a20299850e7012d830399096c180e5cb7c330396232da40e50542e0038f24d4200e7907d2a038a46f8240e1c2923743810300) (_V 13 0x64e8400e8ce2f0c03a2ddd70a700648103990324080e5c3d41103961c5e180e5017a80c38f1ceaec0e7857f0e038a0542e00e200db67c3810100))) (_J 2 (_V 11 0x615f6c0e8c1920403a1ddd70a705e8ad039b0f50440e60087b6039e15fc380e2858582038726f2f80e080db67c3810100) (_J 2 (_C 11 2 (_V 3 0x22401040102) (_C 13 0 (_J 15 (_Z 13 15) (_J 15 (_V 14 0x2bf9aa03a58cb6900e9018438439c0afe1c0e6457f0e03976b31dc0e589583d038f03d9cc0e7a67962038aa598540e1d5fcd50386465b480e0c5ffd643810700) (_V 14 0x1d2d8e03a538bc300e93775c29c0192040e640c90203970f50440e5817a80c38f8cd40a7857f0e038a01b71d0e20e96c703861c5e180e0c0db67c3810100))) (_C 3 6 (_V 13 0x20aae80e9af1db203a5ddd70a705842c039b0192040e643d41103980324080e5e335029e15fc380e285ea0303875e3b640e140db67c3810100) (_J 15 (_Z 13 15) (_J 15 (_V 12 0x3240803a3ddd70a7006481039908cb690e600c90203970684db0e5810557438f8cd40a7857f0e038a17a80c0e1c0db67c3810100) (_V 12 0x6481003a60455330e701f68503994c91540e603ed0a03971388d60e3c0b009039e6ded180e2810180c3882824e40e1c44906c3810500)))))) (_V 9 0x648100e87775c29c0f50440e58087b6039e04de5f0e2058582038715fc380e080db67c3810100)))) (_C 8 0 (_V 13 0x9379700e8f0afb603a20648100e86173ea03a0ddd70a7126f2e03990f50440e61857db03901583dc0e3057f0e03895fd2c00e1c0db67c3810100) (_V 14 0x9bcbe03a326f2f80e881920403a19bcbe00e77775c29c13797c0e683d411039613797c0e4093508038c15fc380e280a72303874de5f00e140db67c3810100))))))))))))) (_V 13 0x1e77980e7e173ea039dddd70a7021ed8039806d4e40e581920403940648100e4871630038c15fc380e2458582038742e7d40e140db67c3810100))))))))))) 29 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f104,f11.1⟩⟩,⟨⟨f11.2,f12.1⟩,⟨f12.2,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f19.1,⟨f19.2,f20⟩⟩⟩,⟨⟨f22,f23⟩,⟨f25.1,⟨f25.2,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,f37⟩,⟨f4.1,⟨f4.2,f40⟩⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,⟨f7,f9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f38 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 33 (_B 10 (_B 5 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_B 4 (_L τ) (_L H)))) (_B 7 (_B 6 (_L y) (_L i)) (_B 8 (_L m) (_B 9 (_L t) (_L (ucQ 2 τ)))))) (_B 15 (_B 12 (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2))) (_B 13 (_L (a/2)) (_B 14 (_L (ρ/2)) (_L (t/2))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L φ) (_L ((a+y+ρ-2*τ+t)/2)))) (_B 19 (_L (0:ℤ)) (_B 20 (_L (0:ℤ)) (_L (((a+y+ρ-2*τ+t)/2+t)/2))))))) (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319071 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1447432 _v4)) (_m 138968 _v5)) (_m 1440824 _v3)) (_m 1440824 _v9)) (_m 411664 _v16)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 3002490))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_19) (_L _cqfbf_6))) (_B 6 (_B 5 (_L _cqfbf_12) (_L _cqfbf_15)) (_B 7 (_L _cqfbf_16) (_L _cqfbf_13)))) (_B 12 (_B 10 (_B 9 (_L _cqfbf_30) (_L (_p _v9))) (_B 11 (_L _cqfbf_8) (_L _cqfbf_9))) (_B 14 (_B 13 (_L (_p _v5)) (_L _cqfbf_0)) (_B 15 (_L _cqfbf_3) (_L _cqfbf_48))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqfbf_44) (_L (_al (_p (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) _v0) (_n 11))) (_p (_a (_a (_s (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3)) (_m 4 _v0)) (_m 4 _v4)) (_n 12)))))) (_B 19 (_L _cqfbf_32) (_L _cqfbf_45))) (_B 22 (_B 21 (_L _cqfbf_10) (_L _cqfbf_11)) (_B 23 (_L _cqfbf_7) (_L _cqfbf_26)))) (_B 28 (_B 26 (_B 25 (_L _cqfbf_17) (_L (_p (_a (_s (_n 1) _v8) (_m 2 _v14))))) (_B 27 (_L _cqfbf_20) (_L _cqfbf_21))) (_B 30 (_B 29 (_L _cqfbf_23) (_L _cqfbf_24)) (_B 31 (_L (_p (_s (_a _v17 _v8) (_m 2 _v20)))) (_B 32 (_L (_p (_a (_s (_n 1) (_a _v17 _v8)) (_m 2 _v20)))) (_L (_p _v1)))))))) (_B 49 (_B 41 (_B 37 (_B 35 (_B 34 (_L _cqfbf_1) (_L _cqfbf_22)) (_B 36 (_L _cqfbf_41) (_L _cqfbf_42))) (_B 39 (_B 38 (_L _cqfbf_27) (_L _cqfbf_4)) (_B 40 (_L _cqfbf_2) (_L _cqfbf_5)))) (_B 45 (_B 43 (_B 42 (_L (_p _v0)) (_L (_p _v3))) (_B 44 (_L (_p _v6)) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))))) (_B 57 (_B 53 (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))) (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0)))) (_B 61 (_B 59 (_B 58 (_L _0) (_L _0)) (_B 60 (_L _0) (_L _0))) (_B 63 (_B 62 (_L _0) (_L _0)) (_B 64 (_L _0) (_B 65 (_L _0) (_L _0)))))))) (_C 2 (-1) (_J 18 (_C 13 (-1) (_C 0 1 (_V 4 0x82e142c082a0112) (_C 8 0 (_V 5 0x22f012e0127010c0107) (_J 14 (_C 12 0 (_V 4 0x231012e01210114) (_C 17 0 (_V 14 0x5d7fbe04b25be1980ec404fe0eb04af0299850ead0908603a8baff7c0e744b60c039b2df0cc0e545fd2c0392016d27081239fc67b038c41f4a80e242923743810300) (_C 20 0 (_V 4 0x2330132012f011f) (_C 0 2 (_V 13 0x25664c0ed07a82203b12c2c100ebf775c2ab1616080ea019204039b0f50440e5413797c39213f7300ec057f0e038e15fc380e240db67c3810100) (_C 10 0 (_V 6 0xc34283514170112200e140c) (_C 14 0 (_V 14 0x3a6c7403b6c2bed80ed7775c2ab85cfa80ea8e9b1d03a70f50440e8419204039b74d8e80e65857db039624d4200ec057f0e038950827c0e1c0db67c3810100) (_C 20 1 (_V 16 0x81465804b70410ae7012d896c1803b50299850ead0908603a82df0cc0e84040a32c049f8146580e744b60c039a02085738126050827c392f2a4e80e38ca226038c41f4a80e242923743810300) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-1) (_C 16 1 (_C 2 (-3) (_J 17 (_J 19 (_V 2 0x4380113) (_J 19 (_V 4 0x143a082a07130811) (_J 19 (_Z 14 19) (_J 19 (_Z 19 42) (_J 19 (_V 3 0x43801130111) (_J 19 (_V 4 0x143a082a08130112) (_V 10 0x3775c2ab0f50440e8419204039b1616080e4c13797c39215fc380e38087b6038c15fc380e240db67c3810100))))))) (_V 11 0x3737140eeb775c2ab19d00aa83d41103a10648100e6c086e783920585820e44087b6038c15fc380e240db67c3810100)) (_C 0 4 (_C 12 1 (_V 13 0x74d8e80ef30afb603b5ddd70aae173ea03aa49bcb80e8419204039b615f6c0e58e9b1d03945f40940ec057f0e03891616080e1c0db67c3810100) (_V 14 0x86e7803bc615f6c0ee96160803b6ddd70aac5858203a8018cac0e8019204039b2c2c100e604373c039513f7300ec0f3bcc038e15fc380e240db67c3810100)) (_V 11 0x26f2f80eed857db03baddd70aac3d41103a10648100e6cf3bcc038e021ed80e3057f0e03891616080e1c0db67c3810100))) (_C 10 1 (_C 2 (-3) (_V 6 0xc3b103a08170112080e080c) (_V 13 0x3737140eec1920403b95858200edb775c2ab1616080ea03d41103a12c2c100e60086e7839213f7300ec0b0490038e15fc380e240db67c3810100)) (_J 17 (_V 12 0x30afb603ba51a8d00ee42d0fac3abc713740e85857db03963a6c740e451739d03b08202f80e3804773b60489011f1e68121cb2444c3810d00) (_V 12 0x30afb603ba1920400ee40ddd703ab43db000ea8f504403a1615f6c0e583a6c7439158e40c0ec15fc3803891debac0e1c36d9f03810400)))) (_V 10 0x4de5f03b8ddd70aac3d41103a10648100e6c57f0e038e021ed80e3057f0e03891616080e1c0db67c3810100))))))))) (_J 16 (_Z 14 16) (_J 16 (_J 15 (_Z 14 15) (_J 15 (_V 11 0x1aca9e412b01843843ab6b31dc0e84afe1c039b10dcf00e409a9a3838f0ed7e80ec046468038e99e5880e245ffd643810700) (_J 15 (_V 11 0x615f6c0eb01843843ab6b31dc0e84afe1c039b26f2f80e3c3b5fa03b001fc3cf0123a679620389010f7320121c5ffd643810700) (_V 11 0x1241e4412b01154cc3ab4c91540e847da14039b26f2f80e3c2a68e03b004e54ad01239b7b4603896e6e280e1c44906c3810500)))) (_V 11 0x3737140eb3775c2ab0f50440e8419204039b021b9e0e48161608390021ed80ec0674028e15fc380e240db67c3810100)))))) (_V 3 0x22d012c0105)) (_V 11 0x3737140eb3775c2ab0f50440e8419204039b19d00ab4585820392021ed80e3057f0e038907a1200e200db67c3810100)) (_J 14 (_V 11 0x615f6c0eb3775c2ab26f2f80ea43d41103a10648100e6cf3bcc038e021ed80e3057f0e03891616080e1c0db67c3810100) (_J 18 (_C 11 0 (_V 3 0x22e010e0104) (_J 37 (_Z 14 37) (_J 37 (_V 5 0x12901270225012d0107) (_J 37 (_V 5 0x4002ae0c29142501128003) (_J 37 (_V 5 0xc29052501120f2d080e) (_J 37 (_V 7 0x102e012901270225010d01070803) (_J 37 (_V 7 0x16290a27142501120a2d300e0a07) (_J 37 (_J 36 (_Z 14 36) (_J 36 (_V 5 0x12901270224012d0107) (_J 36 (_V 5 0x102e01250124010d0803) (_J 36 (_V 5 0x102e04250124010d0803) (_J 36 (_V 13 0x4b2669012bb775c2ab3a6c740e9d857db03a574d8e80e903d41103a10648100e6e66b42038d15fc380e254209f038702593348120c0db67c3810100) (_J 36 (_V 13 0x4b2669012bb775c2ab3a6c740e9f58e1503a574d8e80e903d41103a10648100e6e66b42038d15fc380e254209f038702593348120c0db67c3810100) (_J 36 (_V 12 0x87b6003ae3a6c740eb3775c2ab20aae80e941920403a40f50440e8493508038d15fc380e2458582038710f6c00e0c0db67c3810100) (_J 36 (_V 12 0xd316c03ae35b6680eb3775c2ab2560f40e940648103a40f50440e84a628b038d15fc380e245858203871a62d80e0c0db67c3810100) (_J 36 (_V 12 0xec37003ae3a6c740eb3775c2ab26f2f80e940648103a40f50440e8499989038d15fc380e245858203871d86e00e0c0db67c3810100) (_J 36 (_V 13 0x4155d00eb8e369c03acddd70aac0648103a7223cec0e940c90203a40f50440e849fe0a038d15fc380e245ea03038720aae80e0c0db67c3810100) (_J 36 (_V 13 0x4155d00eb8e369c03acddd70aac0648103a72560f40e940c90203a40f50440e849fe0a038d15fc380e245ea03038720aae80e0c0db67c3810100) (_J 36 (_V 13 0x2835900eb8e369c03acddd70aac0648103a7223cec0e940c90203a40f50440e8493508038d15fc380e245ea030387141ac80e0c0db67c3810100) (_V 13 0x2835900eb8e369c03acddd70aac0648103a72560f40e940c90203a40f50440e8493508038d15fc380e245ea030387141ac80e0c0db67c3810100))))))))))))) (_J 37 (_C 2 0 (_J 16 (_Z 14 16) (_J 16 (_J 34 (_Z 14 34) (_J 34 (_V 5 0x12901270222012d0107) (_J 34 (_V 5 0xd2f642e072201103203) (_J 34 (_V 6 0x342f402e07220410152d2003) (_J 34 (_V 8 0x142f802e07270e220110070d07074003) (_J 34 (_V 8 0x2e2f682e07270e220310072d07073403) (_J 34 (_J 36 (_Z 14 36) (_J 36 (_V 5 0x12901270224012d0107) (_J 36 (_V 5 0x102e01240122010d0803) (_J 36 (_V 5 0x102e01240422010d0803) (_J 36 (_V 8 0x12f142e012702240122020d01070a03) (_J 36 (_V 8 0x12f142e012702240322020d01070a03) (_J 36 (_V 12 0x87b6003ae3a6c740eb3775c2ab0648100e9082aba03a20f50440e8493508038d15fc380e2458582038710f6c00e0c0db67c3810100) (_J 36 (_V 12 0xd316c03ae35b6680eb3775c2ab0192040e909583d03a20f50440e84a628b038d15fc380e245858203871a62d80e0c0db67c3810100) (_J 36 (_V 12 0xec37003ae3a6c740eb3775c2ab0192040e909bcbe03a20f50440e8499989038d15fc380e245858203871d86e00e0c0db67c3810100) (_J 36 (_V 13 0x4155d00eb8e369c03acddd70aac0648103a70324080e9088f3b03a20f50440e849fe0a038d15fc380e245ea03038720aae80e0c0db67c3810100) (_J 36 (_V 13 0x4155d00eb8e369c03acddd70aac0648103a70324080e909583d03a20f50440e849fe0a038d15fc380e245ea03038720aae80e0c0db67c3810100) (_J 36 (_V 13 0x2835900eb8e369c03acddd70aac0648103a70324080e9088f3b03a20f50440e8493508038d15fc380e245ea030387141ac80e0c0db67c3810100) (_V 13 0x2835900eb8e369c03acddd70aac0648103a70324080e909583d03a20f50440e8493508038d15fc380e245ea030387141ac80e0c0db67c3810100))))))))))))) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 5 0x730052f042e02100203) (_C 0 2 (_V 5 0x731142f102e01100803) (_C 8 1 (_V 5 0x13102320127012d0107) (_J 11 (_V 12 0x1529c03b02c2c100ec9028cb03acddd70aac5858203a80648100e943d41103a11a3f400e343f37e038b15fc380e280db67c3810100) (_J 11 (_V 11 0xfb69c0ebc1843843ab2bf8700e95acc7703a120aae80e4074822038d4ca3580e2e67962038a9a9a380e1c5ffd643810700) (_V 12 0x3240803b21920400eb3775c2ab0648100ea01920403a50f50440e840d316c3920a71480e3457f0e038b0fcdf80e1c0db67c3810100))))))))))))) (_C 12 0 (_V 7 0x1030142f102e0821081401120803) (_C 10 (-1) (_J 34 (_Z 14 34) (_J 34 (_V 7 0x2300127022201200115012d0107) (_J 34 (_V 7 0x2300c2e012c0122012001150603) (_J 34 (_V 6 0x830042c012204200415032d) (_J 34 (_V 9 0x230102e0127022201200115010d01070803) (_J 34 (_V 9 0x630022c0127022203200315012d040e0107) (_J 34 (_V 3 0x23101220117) (_C 3 2 (_V 8 0x23102300232012c012201200115012d) (_C 11 1 (_V 3 0x23301320104) (_V 12 0xb72bf03af38bc300ecf775c2ab0648100e943d41103a101529c0e481616083900429380e3457f0e038a1c5e180e0c0db67c3810100)))))))))) (_V 13 0x3cef300ec443db003b042e7d40eb3775c2ab06d4e40e8419204039a182f880e5821ed803951c58c00e3457f0e03891616080e1c0db67c3810100))))) (_C 16 1 (_V 11 0x182f880ec10b9f503afddd70aac21ed803a61e77980e941b53903a11c58c00e3457f0e03891616080e1c0db67c3810100) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 8 (_V 12 0x26f2f83b10648100ec1857db03afddd70aac72044c3a904de5f0e9c3d41103a602bf870e3457f0e038a1af4670e1c0db67c3810100) (_C 3 2 (_V 11 0x3cef300ec81920403b0615f6c0ebf775c2ab17a2b40ea43d41103a6021ed80eb457f0e03891616080e1c0db67c3810100) (_C 11 1 (_V 3 0x23301320104) (_J 11 (_V 3 0x233010b0103) (_J 11 (_C 11 2 (_V 3 0x234010b0104) (_C 13 0 (_J 16 (_Z 14 16) (_J 16 (_V 13 0x1f6d380ed6651ac03b40610e10eacafe1c03a56b31dc0e8482aba03901d20880e3667962038a9a9a380e1c3eda703864ca3580e0c5ffd643810700) (_V 13 0x5b95f80ed4e2f0c03b4ddd70aac1920403a50f50440e84054a703920585820e4010a4e038d15fc380e28b72bf03861c5e180e0c0db67c3810100))) (_C 10 (-5) (_J 34 (_Z 14 34) (_J 34 (_V 5 0x12901270222012d0107) (_J 34 (_V 6 0x20360c29042210170112102d) (_J 34 (_V 6 0x8360c29042204170112102d) (_J 34 (_Z 34 49) (_J 34 (_V 8 0x18361029042708220c170112102d0407) (_J 34 (_V 3 0x23601220117) (_J 16 (_Z 14 16) (_J 16 (_V 12 0x3240803b6ddd70aac13797c3a60648100e941920403a20a71e50e8413797c390021ed80eb457f0e038a1616080e1c0db67c3810100) (_V 12 0x3240803b6ddd70aac3d41103a60648100e941920403a2010a4e0e480f5044390021ed80eb457f0e038a06c5c40e1c0db67c3810100)))))))))) (_V 14 0x10557403b674d8e80ed53797c03b4ddd70aac1920403a50f50440e8482aba039624d4200e3457f0e038a1616080e1ce9b1d038526f2f80e0c0db67c3810100)))) (_V 11 0x1920400ebf775c2ab0648100e981920403a50908340e840d316c3920429380e3457f0e038b1616080e1c0db67c3810100)))))))) (_C 2 0 (_J 16 (_Z 14 16) (_J 16 (_J 34 (_Z 14 34) (_J 34 (_V 5 0x12901270222012d0107) (_J 34 (_V 5 0xd2f642e072201103203) (_J 34 (_V 6 0x342f402e07220410152d2003) (_J 34 (_V 8 0x142f802e07270e220110070d07074003) (_J 34 (_V 8 0x2e2f682e07270e220310072d07073403) (_J 34 (_V 13 0x2835900eb8e369c03acddd70aac0648103a70324080e949583d03a20f50440e8493508038d15fc380e245ea030387141ac80e0c0db67c3810100) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 5 0x730052f042e02100203) (_C 0 2 (_V 5 0x731142f102e01100803) (_C 8 1 (_V 5 0x13102320127012d0107) (_J 11 (_V 12 0xbd40603b23706840eb3775c2ab1616080ea00c90203a50f50440e8407d760390171b380e3443f0a038b15fc380e280db67c3810100) (_J 11 (_V 12 0x15fcd503af0610e10eac2bf8703a715fc380e95acc7703a12560f40e400f67303ad465b480e2e67962038aa598540e1c5ffd643810700) (_V 12 0x465b483b20c90200eb3775c2ab0739650ea00c90203a50f50440e84105574390083e950e3457f0e038b0edca30e1c0db67c3810100))))))))))))) (_C 12 0 (_V 7 0x1030142f102e0821081401120803) (_C 10 (-1) (_J 34 (_Z 14 34) (_J 34 (_V 7 0x2300127022201200115012d0107) (_J 34 (_V 7 0x2300c2e012c0122012001150603) (_J 34 (_V 6 0x830042c012204200415032d) (_J 34 (_V 9 0x230102e0127022201200115010d01070803) (_J 34 (_V 9 0x630022c0127022203200315012d040e0107) (_J 34 (_V 13 0x141ac80ec10b9f503acddd70aac0648103a70324080e946d4e403a20542e00e842835903951ac6bc0e3457f0e038917a80c0e1c0db67c3810100) (_C 3 2 (_V 8 0x23102300232012c012201200115012d) (_C 11 1 (_V 3 0x23301320104) (_V 13 0x3a5b1c0ebce2f0c03b3ddd70aac0648103a70324080e943d41103a101b71d0e4817a80c3908cd40ab457f0e038a1c5e180e0c0db67c3810100)))))))))) (_V 13 0x3cef300ec443db003b042e7d40eb3775c2ab06d4e40e8419204039a182f880e5821ed803951c58c00e3457f0e03891616080e1c0db67c3810100))))) (_C 20 (-1) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 7 (_V 12 0x20aae83b15e3b640ebf775c2ab1a260d0ea4169d843a70f50440e980c90203a50388890e3457f0e038a1bbd690e1c0db67c3810100) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_C 3 2 (_V 12 0xda9c803b35e3b640ebf775c2ab1610b00ea40648103a70f50440e980c90203a58cd40ab457f0e038917a80c0e1c0db67c3810100) (_C 11 1 (_V 3 0x13302340104) (_J 11 (_V 3 0x234010b0103) (_J 11 (_C 11 2 (_V 3 0x235010b0104) (_C 13 0 (_J 16 (_Z 14 16) (_J 16 (_V 14 0x2bf9aa03b68cb6900ed41843843ab0afe1c0e9c57f0e03a56b31dc0e849583d039003d9cc0eb667962038aa598540e1d5fcd50386465b480e0c5ffd643810700) (_V 14 0x1d2d8e03b638bc300ed7775c2ab0192040e9c0c90203a50f50440e8406dc7439205ea030e4233502ad15fc380e28e96c703861c5e180e0c0db67c3810100))) (_C 16 3 (_V 13 0x13797c0ebe560f403b7e9b1d00ed7775c2ab26f2f80e9d3797c03a50f50440e8493508038d15fc380e28f4240038774d8e80e0c0db67c3810100) (_C 10 (-5) (_J 34 (_Z 14 34) (_J 34 (_V 5 0x12901270222012d0107) (_J 34 (_V 6 0x20380c29042210170112102d) (_J 34 (_V 6 0x8380c29042204170112102d) (_J 34 (_Z 34 49) (_J 34 (_V 8 0x18381029042708220c170112102d0407) (_J 34 (_V 3 0x23801220117) (_C 20 (-3) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 25 (_V 8 0x83a28381029042714220112102d0407) (_J 35 (_Z 14 35) (_J 35 (_V 5 0x12901270223012d0107) (_J 35 (_V 8 0x603a80393c294423401f201d0512802d) (_J 35 (_V 8 0xc3a103954292223081f041d0712762d) (_J 35 (_Z 35 49) (_J 35 (_V 7 0xc3a1029042714230112102d0407) (_J 35 (_V 8 0x439012901270123021f011d012d0107) (_C 11 3 (_V 7 0x403b28380c2914220112142d2004) (_J 2 (_V 3 0x23b01030102) (_J 2 (_C 11 4 (_V 3 0x23c01040102) (_C 2 3 (_J 16 (_Z 14 16) (_J 16 (_V 13 0x57f3540ef632da403bc0610e10eac2bf8703a715fc380e95acc7703a12560f40e400f67303ad99e5880e2a966150387465b480e0c5ffd643810700) (_V 13 0x3a5b1c0ef4e2f0c03bcddd70aac0648103a70324080e943d41103a101b71d0e4817a80c3908cd40ab457f0e038a1c5e180e0c0db67c3810100))) (_C 13 1 (_V 3 0x23e013d0106) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) (-2) (_V 2 0x43f0112) (_C 16 7 (_V 12 0x82aba03c04de5f00ef7775c2ab0de5f60ea426f2f83a70f50440e984de5f03a5079de60e3457f0e038a1fd2c60e1c0db67c3810100) (_C 8 0 (_V 11 0x1ea0880f041920403c013797c0eff775c2ab0f50440e9c3d41103a6116f1c0eb457f0e038a25664c0e1c0db67c3810100) (_V 12 0x25b0603c11055740efc3240803bdddd70aac0c90203a80324080e943d41103a10429380e3457f0e038a12f2000e1c0db67c3810100))))))) (_V 9 0x648100edf775c2ab0f50440e8413797c392021ed80eb458582038715fc380e080db67c3810100)))))))))))) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 26 (_V 15 0xe065c80ee80d8bce004b9064bff3812e01f323c3abc6c6480ea22749903a61c44480e940c97fe704a201b179c0127b62f38039c47de100e4a739ff03adc5ddf80e287b6a5c3810900) (_C 0 0 (_V 15 0x7032e40eeec2c1003b95858200ee04b60c03b70299850ead0908603a82df0cc0e98b0b0403a25858200e78b0b04039c0e9b1d0e48ef964038d41f4a80e282923743810300) (_J 16 (_Z 14 16) (_J 16 (_V 15 0x3383180ee4b266f03b80299850eac3a6c743a8096c180e945933783a22df0cc0e8467063039e0ce0c60e703a6c74390083e950e3507d2a038a33a6fb0e1c2923743810300) (_J 2 (_V 6 0xc3b283814220112142d2002) (_J 2 (_V 14 0x26e76803b905330a0eacc3bc103a812d8300e956f86603a14dced00e789b9da039c056dc10e4853952c3905df58c0e360fa54038a5c65c00e085246e83810600) (_V 9 0x648100edf775c2ab0f50440e8413797c392021ed80eb458582038715fc380e080db67c3810100))))))))))))))) (_C 8 0 (_V 14 0x1d363a03b9c2bed80ee01920403b7013797c012d7775c2ab3a6c740e9c3d41103a1615f6c0e5893508038d15fc380e294209f03879bcbe00e0c0db67c3810100) (_V 14 0x9bcbe03b926f2f80ee01920403b79bcbe00edb775c2ab13797c0ea03d41103a113797c0e5893508038d15fc380e280a72303874de5f00e140db67c3810100)))))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-6) (_J 16 (_Z 14 16) (_J 16 (_V 12 0x3240803afddd70aac0648103a708cb690e980c90203a50684db0e841055743908cd40ab457f0e038b17a80c0e1c0db67c3810100) (_V 12 0xc90203b5ddd70aac0648103a70f50440e980c90203a5016ecf0e480dbe4039003b0dc0eb457f0e038b09e9cc0e1c0db67c3810100))) (_V 13 0x482ab40ebc5842c03b516ecf00ed3775c2ab0192040e9c3d41103a60324080e94560f7038d15fc380e2c5ea0303870b76780e0c0db67c3810100)))))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-3) (_C 10 (-2) (_J 34 (_Z 14 34) (_J 34 (_V 5 0x12901270222012d0107) (_J 34 (_V 12 0x6038f03b2ddd70aac0648103a70f50440e980c90203a51a0bc80e8a33502adabb8400e3857f0e038a17a80c0e1c0db67c3810100) (_J 34 (_V 13 0x180e3c0ec83dc6403b4ddd70aac0648103a70f50440e980c90203a50494c00e881ee3203971603dc0eb457f0e038a17a80c0e1c0db67c3810100) (_J 34 (_Z 34 49) (_J 34 (_V 13 0x16e90c0ec86b95c03b4ddd70aac1406503a70f50440e980c90203a506df200e8835cae0397116f1c0eb457f0e038a1b179c0e1c0db67c3810100) (_J 34 (_Z 34 51) (_J 11 (_V 6 0x1320a3403290522052d080b) (_J 11 (_V 12 0x4ac1e83b2c9020abf775c2ab0192040e9c0c90203a50f50440e8633502ad04b60c0e2c57f0e038a17a80c0e1c0db67c3810100) (_V 12 0x4155d03b20c90200ebf775c2ab0192040e9c12d8303a60324080e942a68e03a18cd40ab457f0e038b17a80c0e1c0db67c3810100)))))))))) (_V 12 0x13797c03af26f2f80ed3775c2ab0429380ea43d41103a60648100e6834c5b0396115aa40e3457f0e038a1616080e1c0db67c3810100)) (_V 12 0x1a260d03b30b76780ec405ba43004af0455330eac087b603a74c91540e983ed0a03a5601cd40e35b7b46038a708d000e1c44906c3810500)))) (_J 17 (_J 16 (_Z 14 16) (_J 16 (_V 14 0x232da403b0b266f00ebc0a66143ab300e6a0ea025b0603a52df0cc0e85196d2039e232da40e700dd2b8390564b9e0e3507d2a038a1233ae0e1c2923743810300) (_V 14 0x2a170003b0ce0c600ebc0a66143ab3a6c740ea025b0603a52df0cc0e8550b80039e2a17000e7006e95c3906793040e3507d2a038aec480a1c2923743810300))) (_V 14 0x2a170003b0ce0c600ebc0a66143ab3a6c740ea025b0603a52df0cc0e8550b80039e2a17000e7006e95c3916793040e3507d2a038aec480a1c2923743810300))))))))))))) (_J 34 (_Z 14 34) (_J 34 (_V 5 0x12901270222012d0107) (_J 34 (_V 4 0xc291422800e0108) (_J 34 (_V 5 0xc2905220f2d080e0108) (_J 34 (_V 6 0x22901270222082e0112010d) (_J 34 (_V 7 0x20290a2714220a120a2d300e0108) (_J 34 (_V 11 0x33a6b00eb3775c2ab0f50440e98b6e2f03a20648100e6c7a09203ae1616080e48ae679038d15fc380e240db67c3810100) (_J 37 (_Z 14 37) (_J 37 (_V 5 0x12901270225012d0107) (_J 37 (_V 4 0xc291425800e0108) (_J 37 (_V 5 0xc2905250f2d080e0108) (_J 37 (_V 6 0x22901270225082e0112010d) (_J 37 (_V 7 0x20290a2714250a120a2d300e0108) (_J 37 (_V 12 0xce9ac03acddd70aac3d41103a62db8bc0e941920403a20648100e687a09203ae1616080e48ae679038d15fc380e240db67c3810100) (_J 37 (_C 17 (-1) (_J 35 (_Z 14 35) (_J 35 (_V 5 0x12901270223012d0107) (_J 35 (_V 4 0xc291423802e0108) (_J 35 (_V 5 0xc2905230f2d080e0108) (_J 35 (_V 6 0x22901270223082e0112010d) (_J 35 (_V 7 0x20290a271423302e0a120a0c0108) (_J 35 (_V 12 0xddd703ab0eeb260ea0661e003a61920400e947759303a323b9900e8525b3e83923d66520e355fc38038910b9f50e2036d9f03810400) (_C 2 0 (_V 7 0x1030082f022704230212062d0108) (_V 11 0x1920400ec3775c2ab0d0dd40ea43d41103a60648100e945858203920429380e3457f0e038a034c5b0e200db67c3810100))))))))) (_V 13 0x1e09480ebc1bbae03ab0782520ea1ea08803a63240800e943c129039ca92dee0e48df42d838d4773200e29a1ba8038923af830e206db3e03810800)) (_C 3 1 (_V 11 0x3cef300ebd857db03acddd70aacb6e2f03a90f50440e9819204039b1616080e48087b603ad15fc380e240db67c3810100) (_C 2 0 (_V 12 0xe96c703b00661e00ebf775c2ab0192040e9c0c90203a50f50440e845ea0303928cd40ab457f0e038907a1200e200db67c3810100) (_J 11 (_V 12 0x1857db03b0ddd70aacb6e2f03a90f50440e981920403a20648100e68585820392021ed80eb49bcbe038b15fc380e280db67c3810100) (_J 11 (_V 12 0x1154cc3ab2824e40ea41f68503a74c91540e983ed0a03a576483c0e480b00903ad1920400e2db7b46038a178ed90e2044906c3810500) (_V 11 0xddd70aac1b17103a90f50440e981920403a20648100e68585820392021ed80eb457f0e038b04de5f0e200db67c3810100))))))))))))))))))))))) 44 ⟨⟨⟨⟨⟨⟨bad,f10⟩,⟨f108,f11.1⟩⟩,⟨⟨f11.2,f12.1⟩,⟨f12.2,f13⟩⟩⟩,⟨⟨⟨f14,f15⟩,⟨f16,f17⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,f21⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f26,f27⟩⟩,⟨⟨f3.1,f3.2⟩,⟨f31.1,f31.2⟩⟩⟩,⟨⟨⟨f32.1,f32.2⟩,⟨f33,f34⟩⟩,⟨⟨f35.1,f35.2⟩,⟨f38.1,⟨f38.2,f4.1⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f4.2,f43⟩,⟨f44,f45⟩⟩,⟨⟨f46,f5⟩,⟨f6.1,f6.2⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f37 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 30 (_B 9 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_B 8 (_L m) (_L t))))) (_B 14 (_B 11 (_B 10 (_L (ucQ 2 τ)) (_L ((a+y+ρ-2*τ)/2))) (_B 12 (_L (τ/2)) (_B 13 (_L (a/2)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L (0:ℤ))) (_B 17 (_L φ) (_B 18 (_L (0:ℤ)) (_L (if (1:ℤ) ≤ a then (1:ℤ) else 0))))))) (_B 22 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319071 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1447432 _v4)) (_m 138968 _v5)) (_m 1440824 _v3)) (_m 1440824 _v9)) (_m 411664 _v16)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_m 283376 _v18)) (_n 0))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_9) (_B 4 (_L _cqfbf_6) (_L _cqfbf_12)))) (_B 8 (_B 6 (_L (_p _v4)) (_B 7 (_L _cqfbf_14) (_L (_p _v9)))) (_B 9 (_L _cqfbf_8) (_B 10 (_L (_p _v5)) (_L _cqfbf_0))))) (_B 16 (_B 13 (_B 12 (_L _cqfbf_3) (_L _cqfbf_33)) (_B 14 (_L _cqfbf_51) (_B 15 (_L _cqfbf_34) (_L (_p (_s (_n 1) _v18)))))) (_B 19 (_B 17 (_L _cqfbf_10) (_B 18 (_L _cqfbf_11) (_L _cqfbf_7))) (_B 20 (_L _cqfbf_26) (_B 21 (_L _cqfbf_20) (_L _cqfbf_21)))))) (_B 33 (_B 27 (_B 24 (_B 23 (_L (_p _v1)) (_L _cqfbf_1)) (_B 25 (_L _cqfbf_22) (_B 26 (_L _cqfbf_42) (_L _cqfbf_4)))) (_B 30 (_B 28 (_L _cqfbf_27) (_B 29 (_L _cqfbf_2) (_L _cqfbf_5))) (_B 31 (_L (_p _v0)) (_B 32 (_L (_p _v3)) (_L (_p _v6)))))) (_B 39 (_B 36 (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))) (_B 37 (_L _0) (_B 38 (_L _0) (_L _0)))) (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))))) (_J 14 (_C 16 (-1) (_C 10 (-1) (_J 11 (_V 6 0x28230c1e1413200b14090106) (_J 12 (_Z 11 12) (_J 12 (_J 24 (_Z 11 24) (_J 24 (_V 5 0x11e011c021801240105) (_J 24 (_V 4 0xc1e1418800b0106) (_J 24 (_V 5 0xc1e05180f24080b0106) (_J 24 (_V 7 0x2823141e041c08181413010c1024) (_J 24 (_V 7 0x1823141e041c08180c13010c1024) (_J 24 (_V 3 0x22301180113) (_V 3 0x12201180114)))))))) (_J 12 (_V 13 0x1179098128c06eeb83a06498890e787a82203970c90200e562f213039308a5e00e8442e7d438c9005fc0e90afe1c03875e59ef0e141b6cf83810200) (_V 5 0x28230f1e1413010c1424))))) (_J 11 (_V 13 0xc2bed80e8d6c5d703a2ddd70a82173ea039f0f50440e5d857db03940452f00e84e9b1d038e5f40940e9057f0e03871616080e140db67c3810100) (_V 13 0xc2bed80e8f775c2a00f50440e5c192040395615f6c0e48114bc03a13a6c740e3a173ea038b5f40940e2857f0e03871616080e140db67c3810100))) (_J 11 (_V 12 0x1920403a2ddd70a803d411039a0452f00e843d411038e15fc380e2c087b6038915fc380e1c13797c3861616080e140db67c3810100) (_J 12 (_Z 11 12) (_J 12 (_C 11 0 (_V 3 0x224010b0104) (_J 27 (_Z 11 27) (_J 27 (_V 5 0x11e011c021b01230105) (_J 27 (_V 5 0x4002a40c1e141b01068003) (_J 27 (_V 5 0xc1e051b0f23080b0106) (_J 27 (_V 7 0x1024011e011c021b010a01050803) (_J 27 (_V 7 0x1a1e0a1c141b010c0a23300b0605) (_J 27 (_V 13 0x10b9f5012901920403a2ddd70a81857db039b0f50440e5c114bc03a13a6c740e397d025038a15fc380e1c58582038585cfa80e0c0db67c3810100) (_J 27 (_C 16 1 (_C 8 0 (_V 5 0x226011e011c01230105) (_V 14 0xb0b0403a65b175c0e94042e7d404a4ddd70a8058582039d615f6c0e6c3d411039a0452f00e857f4b0038e75569c0e2857f0e038785cfa80e0c0db67c3810100)) (_C 2 0 (_V 5 0x14261024080e01060803) (_C 8 0 (_V 5 0x227011e011c01230105) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_C 3 2 (_V 13 0x2c2c100e9d857db03a60648100e94f3bcc03a9ddd70a800632b039e1616080e743d411039a0452f00e844fdcc038a15fc380e1c0db67c3810100) (_C 11 1 (_V 3 0x22a01290104) (_V 14 0x37371403a76481000ea81154cc3a06e6e280e747da14039b4c91540e68567ac03a1cdd7ac0e3a0cf10038a6ded180e205b175c3863240800e0c44906c3810500))) (_V 12 0x4de5f03a82c2c100e9c1920403a5ddd70a8058582039d0f50440e68114bc03a125664c0e384fdcc038a15fc380e200db67c3810100))))) (_C 16 0 (_V 14 0x2f1db203a5010b9f501293775c2a030afb60e71857db039b0f50440e5c114bc03a109bcbe0e38ba437838a15fc380e1d1b16f838585cfa80e0c0db67c3810100) (_C 2 0 (_V 5 0x14261024080e01060803) (_C 8 0 (_V 5 0x227011e011c01230105) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 8 (_V 13 0x9bcbe0ea0d7a3383a7615f6c0e981920403a5ddd70a800632b039e1616080e743d411039a0452f00e8476cfb838a15fc380e200db67c3810100) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-3) (_C 3 2 (_V 13 0x2c2c100e9d857db03a60648100e94f3bcc03aaddd70a800632b039e1616080e743d411039a0452f00e844fdcc038a15fc380e1c0db67c3810100) (_C 11 1 (_V 3 0x22b012a0104) (_J 2 (_V 3 0x22b01030102) (_J 2 (_C 11 2 (_V 3 0x22c01040102) (_V 14 0x3b241e03a73240800eb01154cc3a06e6e280e743ed0a039b4c91540e68567ac03a1c46b940e39ce206038a6ded180e205e3b643861920400e0c44906c3810500)) (_V 12 0xb0b0403a70648100e97775c2a01616080e743d41103970452f00e8458582038e13f7300e2813797c38615fc380e080db67c3810100))))) (_V 13 0x26f2f80ea014e4603a70648100e95857db03a9ddd70a8058582039d0f50440e68114bc03a15fd2c00e39398e9038a15fc380e200db67c3810100))))))))))))))) (_J 12 (_V 12 0x1920403a2ddd70a8013797c39e0f50440e5c114bc03a104de5f0e30087b603a337e9b80e2c57f0e038724b1250e140db67c3810100) (_V 12 0x1920403a2ddd70a803a6c7439e0f50440e5c114bc03a104de5f0e30087b603a385cfa80e2c57f0e03871616080e140db67c3810100)))))) (_C 8 0 (_V 5 0x223011c010e01090105) (_J 11 (_J 13 (_Z 11 13) (_C 2 (-1) (_C 8 1 (_V 7 0x10261425081f081c080901060805) (_C 4 0 (_C 12 1 (_V 7 0x22801270226011d011701100124) (_C 8 2 (_V 14 0x538f283a91ea0880ea3775c2a00a71e50e701920403950f50440e44114bc038f04de5f0e3457f0e038b0c90bd0e2457f0e03872087ed0e140db67c3810100) (_V 13 0x9bcbe0ea7775c2a004de5f0e743d41103970648100e54114bc038f04de5f0e340afe1c3a415fc380e2c57f0e03871137a90e140db67c3810100))) (_V 13 0x1137a90e9c26f2f83a6ddd70a8013797c39d0f50440e5c1920403950452f00e3c13797c38d02bf870e9057f0e038b15fc380e1c0db67c3810100))) (_V 12 0x1857db03a5ddd70a803d41103970648100e54114bc03a226f2f80e38f3bcc038b021ed80e2457f0e03871616080e140db67c3810100))) (_J 12 (_Z 11 12) (_J 12 (_J 25 (_Z 11 25) (_J 25 (_Z 25 35) (_J 25 (_V 12 0x3775c2a00d0ebc0e643d41103970648100e54114bc03a21debac0e3816160838c021ed80e90f6552038b15fc380e1c0db67c3810100) (_J 25 (_V 5 0x5190c0e0f24080b0106) (_J 25 (_V 6 0x11c0219010e080b010a0105) (_J 25 (_V 7 0xa1c14191a0e010c0a24300b0605) (_J 25 (_C 11 0 (_V 3 0x225010b0104) (_C 1 0 (_V 12 0x13245503a60455330e807da140399159eb00e8920fcb038e16c5d70e3053386038a3bac980e20c902003871356cc0e1444906c3810500) (_C 2 0 (_V 13 0x2dcafc0e9c330f003a5ddd70a801920403990f50440e5c114bc038f0585820e3010a4e038a15fc380e1c054a703860661e00e0c0db67c3810100) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 8 (_V 13 0x698b60ea16c5d703a70698b60e8f775c2a00648100e643d41103970452f00e8882aba038e0ac1ee0e2857f0e03881616080e140db67c3810100) (_C 16 1 (_V 12 0x60be203a942e7d40e9f775c2a01e77980e643d41103970452f00e8821ed8038e1c58c00e2857f0e03871616080e140db67c3810100) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-2) (_C 3 2 (_V 12 0x1920403a9615f6c0e9cf3bcc03abddd70a803d41103970452f00e889bcbe038e021ed80e9057f0e03871616080e140db67c3810100) (_C 11 1 (_V 3 0x22c012b0104) (_V 13 0x6481000eb01154cc3a01f68500e65324550397159eb00e8920fcb038e16c5d70e3053386038a6ded180e204d5b303853240800e0c44906c3810500))) (_V 13 0x1f68500ea49bcbe03a8013797c0129ebd15703aa0455330e804de5f039d4c91540e5c567ac038f9131a80e29b7b4603885af4ac0e1444906c3810500))))))) (_J 25 (_C 11 0 (_V 3 0x225010b0104) (_C 1 0 (_C 12 0 (_V 4 0x22701260110010e) (_V 12 0x9bcbe03a7ddd70a8010a4e03960648100e544de5f03910452f00e3c13797c38c021ed80e9057f0e0388029c8c0e140db67c3810100)) (_C 2 0 (_V 13 0x7324340e9cb17ec03a501bbae0e800c90203991ea0880e5c22978038f0b0b040e302149c038a2bf8700e1c0f4aec386162fd80e0c1b6cf83810200) (_C 10 (-1) (_J 24 (_Z 11 24) (_J 24 (_Z 24 35) (_J 24 (_V 12 0x479de004a70299850e8012d8303990d316c0e60b7c3303970cf8d00e89f5512038e0c7ba80e2907d2a03884242180e142923743810300) (_J 24 (_V 4 0x4270118040e0324) (_J 24 (_V 13 0x5b175c0e9c1a62d83a3ddd70a800648103990698b60e603d41103970452f00e889583d038e0ac1ee0e2857f0e03881616080e140db67c3810100) (_J 24 (_V 13 0x6848c80e9c34c5b03a3ddd70a800648103990d316c0e603d41103970452f00e88ca498038e0429380e2857f0e03881616080e140db67c3810100) (_J 24 (_V 12 0x13797c03a7ddd70a800648103990d316c0e603d41103970452f00e8860be2038e115aa40e2857f0e03881616080e140db67c3810100) (_C 3 2 (_V 6 0x228012702290118010e0124) (_C 11 1 (_V 3 0x22a01290104) (_V 13 0x6481000ea81154cc3a007da140e65324550397159eb00e897f35a038e16c5d70e3053386038a6ded180e204d5b303853240800e0c44906c3810500)))))))))) (_V 14 0x13797c03a83a6c740e9c87b6003a5ddd70a803d41103970648100e549bcbe03920452f00e3c93508038a15fc380e1c58582038510f6c00e0c0db67c3810100))))) (_J 25 (_C 3 1 (_V 12 0x25b0603a5ddd70a800648103990f50440e5c114bc03a213797c0e3813797c38c8cd40a9057f0e0387029c8c0e140db67c3810100) (_C 10 (-1) (_J 24 (_Z 11 24) (_J 24 (_Z 24 35) (_J 24 (_V 4 0x802514180c0e0106) (_J 24 (_V 5 0x82505180c0e0f240106) (_J 24 (_V 6 0x825011c0218010e010a0105) (_J 24 (_V 7 0x30250a1c14181a0e010c0a240605) (_J 24 (_V 3 0x22601180113) (_V 13 0xfb4280e9b775c2a00192040e641f68503980f50440e5c114bc03a219c18c0e38150b8038c0866e80e9057f0e0388010a880e140db67c3810100)))))))) (_V 13 0xc2bed80e990f6c003a503775c0e80f504403971920400e5120fcb0392114bc00e3c3a6c7438c58e40c0e295fc3803871debac0e1436d9f03810400))) (_J 25 (_V 13 0x455330e801f685039c0fb4280e65324550397159eb00e8940650038e16c5d70e300c902038b1ca82c0e29b7b4603871b30e00e1444906c3810500) (_J 25 (_V 13 0x455330e801f685039c0fb4280e65324550397159eb00e8972a58038e178ed90e3033d01038a15fc380e215fc380387180cd80e1444906c3810500) (_J 25 (_C 11 0 (_V 3 0x225010b0104) (_C 1 0 (_C 12 0 (_V 4 0x22701260110010e) (_V 12 0x9bcbe03a7ddd70a8010a4e03960648100e544de5f03910452f00e3c13797c38c021ed80e9057f0e0388029c8c0e140db67c3810100)) (_C 2 0 (_V 14 0xd694403a7130bd00e97775c2a00192040e700c90203990f50440e5c114bc038f05ea030e300a5cd038a15fc380e1c054a703860985e80e0c0db67c3810100) (_C 10 (-1) (_J 24 (_Z 11 24) (_J 24 (_Z 24 35) (_J 24 (_V 13 0x11e7780129c25b0603a30299850e8025b0603990d316c0e60b7c3303970cf8d00e89bcc89038e0c7ba80e2907d2a03884242180e142923743810300) (_J 24 (_V 4 0x4270118040e0324) (_J 24 (_V 13 0x5b175c0e9c26f2f83a3ddd70a800c90203990698b60e603d41103970452f00e8882aba038e0ac1ee0e2857f0e03881616080e140db67c3810100) (_J 24 (_V 13 0x6848c80e9c4155d03a3ddd70a800c90203990d316c0e603d41103970452f00e88b7715038e0429380e2857f0e03881616080e140db67c3810100) (_J 24 (_V 13 0x4de5f00e9c0c90203a3ddd70a800c90203990d316c0e603d41103970452f00e884de5f038e115aa40e2857f0e03881616080e140db67c3810100) (_C 3 2 (_V 6 0x228012702290118010e0124) (_C 11 1 (_V 3 0x22a01290104) (_V 14 0x19204003aa0455330e801f685039c0fb4280e65324550397159eb00e8940650038e16c5d70e3033d01038a6ded180e206cc3803853240800e0c44906c3810500)))))))))) (_V 14 0x13797c03a83a6c740e9c87b6003a5ddd70a803d41103970648100e549bcbe03920452f00e3c93508038a15fc380e1c58582038510f6c00e0c0db67c3810100))))) (_C 11 0 (_V 3 0x225010b0104) (_C 12 0 (_C 2 0 (_V 7 0x1427102610250817081001060803) (_C 10 (-1) (_J 24 (_Z 11 24) (_J 24 (_Z 24 35) (_J 24 (_V 5 0x1270c250118010e0603) (_J 24 (_V 4 0x4270118040e0324) (_J 24 (_V 5 0x82501230118010a0403) (_J 24 (_V 6 0x127042501230118010e0203) (_J 24 (_V 14 0xe9b1d03a721ed800e940c90203a3ddd70a800c902039923cef00e603d41103970452f00e3c93508038a15fc380e1c58582038510f6c00e0c0db67c3810100) (_C 3 2 (_V 6 0x228012702290118010e0124) (_C 11 1 (_V 3 0x22a01290104) (_J 2 (_V 3 0x22a01030102) (_J 2 (_C 11 2 (_V 3 0x22b01040102) (_C 16 3 (_V 14 0x4de5f03a79583d00eb3a6c7403abddd70a809bcbe039c4de5f00e643d41103970452f00e3c93508038a15fc380e20f4240038574d8e80e0c0db67c3810100) (_V 11 0x648100eb3775c2a00f50440e5c114bc03a213797c0e3813797c38c021ed80e9057f0e0388029c8c0e140db67c3810100))) (_V 11 0xddd70a803d41103970648100e54114bc03a213797c0e3813797c38c021ed80e900a723038515fc380e080db67c3810100)))))))))))) (_V 14 0x13797c03a83a6c740e9c87b6003a5ddd70a803d41103970648100e549bcbe03920452f00e3c93508038a15fc380e1c58582038510f6c00e0c0db67c3810100))) (_V 12 0x9bcbe03a6ddd70a8010a4e03960648100e544de5f03910452f00e3c13797c38c021ed80e9057f0e0388029c8c0e140db67c3810100))))))))))))))) (_J 12 (_V 12 0x3775c2a00f50440e5c1920403950452f00e8813797c38e04de5f0e30087b603a437e9b80e2c57f0e038724b1250e140db67c3810100) (_V 12 0x3775c2a00f50440e5c1920403950452f00e883a6c7438e04de5f0e30087b603a485cfa80e2c57f0e03871616080e140db67c3810100))))))) 33 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f104,⟨f11.1,f11.2⟩⟩⟩,⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨f20,f21⟩,⟨f22,⟨f26,f27⟩⟩⟩,⟨⟨f3.1,⟨f3.2,f35.1⟩⟩,⟨f35.2,⟨f37,f38⟩⟩⟩⟩⟩,⟨⟨⟨⟨f4.1,f4.2⟩,⟨f47,⟨f49,f5⟩⟩⟩,⟨⟨f50,⟨f6.1,f6.2⟩⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f25 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f26 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f118 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by omega
 have f115 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  have ha0:=s.ha
  clear * - info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 30 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L t) (_L (ucQ 2 τ))) (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L φ)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319071 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1447432 _v4)) (_m 138968 _v5)) (_m 1440824 _v3)) (_m 1440824 _v9)) (_m 411664 _v16)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 3936928))))) (_L (_p _v7))) (_B 3 (_L _cqfbf_9) (_L _cqfbf_19))) (_B 6 (_B 5 (_L _cqfbf_6) (_L _cqfbf_12)) (_B 7 (_L _cqfbf_7) (_L (_p _v4))))) (_B 12 (_B 10 (_B 9 (_L _cqfbf_35) (_L (_p _v9))) (_B 11 (_L _cqfbf_8) (_L (_p _v5)))) (_B 14 (_B 13 (_L _cqfbf_0) (_L _cqfbf_3)) (_B 15 (_L (_p (_s _v0 (_n 1)))) (_B 16 (_L (_p (_g (_s _v0 (_n 1))))) (_L _cqfbf_20)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L _cqfbf_21) (_L _cqfbf_22)) (_B 20 (_L _cqfbf_42) (_L (_p _v1)))) (_B 23 (_B 22 (_L _cqfbf_1) (_L _cqfbf_2)) (_B 24 (_L _cqfbf_5) (_B 25 (_L (_p _v6)) (_L _0))))) (_B 30 (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_C 8 0 (_V 5 0x2190116010e010b0107) (_J 13 (_V 12 0xb0b040399ddd70a605858203970f50440e541920403911616080e3c4fdcc039a15fc380e3457f0e038904de5f0e200db67c3810100) (_C 11 0 (_V 3 0x21b010d0105) (_C 10 (-1) (_J 18 (_Z 13 18) (_J 18 (_Z 18 25) (_J 18 (_V 5 0x40029b14120c0e01088004) (_J 18 (_V 5 0x5120c0e0f1a080d0108) (_J 18 (_V 5 0x81b01190112010c0404) (_J 18 (_V 6 0x601b141914120c0e01083004) (_J 18 (_V 12 0x42e7d4049bddd70a603d4110395615f6c0e481920403913a6c740e3d7d025038c15fc380e2458582038785cfa80e100db67c3810100) (_J 19 (_Z 13 19) (_J 19 (_Z 19 25) (_J 19 (_V 6 0x201c041310120c0e101a0108) (_J 19 (_V 5 0x5130c0e0f1a080d0108) (_J 19 (_V 7 0x281c1419141314120c0e300d0108) (_J 19 (_V 5 0x141914130c0e300d0108) (_J 19 (_C 2 1 (_V 5 0x141d101b080f01080804) (_J 2 (_V 11 0x5b175c0e77775c2980f50440e5419204039320aae80e3810a4e038c15fc380e285858203871a62d80e080db67c3810100) (_J 2 (_C 11 2 (_V 3 0x21e01050102) (_V 12 0x192040039e0455330e613245503951f68500e4c4b60c038f14ce180e31b7b46038a16c5d70e21b9b8a03873240800e1044906c3810500)) (_V 10 0x3775c2980f50440e541920403920648100e40087b6039a04de5f0e2058582038715fc380e080db67c3810100)))) (_J 19 (_C 2 1 (_V 5 0x141d101b080f01080804) (_J 2 (_V 11 0x5b175c0e77775c2980f50440e540648103932560f40e3810a4e038c15fc380e285858203871a62d80e080db67c3810100) (_J 2 (_C 11 2 (_V 3 0x21e01050102) (_V 12 0x192040039e0455330e6132455039507da140e4c12d83038e14ce180e31b7b46038a16c5d70e21b9b8a03873240800e1044906c3810500)) (_V 10 0x3775c2980f50440e541920403920648100e40087b6039a04de5f0e2058582038715fc380e080db67c3810100)))) (_J 19 (_C 2 1 (_V 5 0x141d101b080f01080804) (_V 11 0x1f68500e77775c2980f50440e540648103930c90200e3a335029a15fc380e280d316c3881616080e1c0db67c3810100)) (_J 19 (_V 13 0x1c44480e700c9020399ddd70a603d41103950324080e4c38889039204b60c0e381b539039a15fc380e28150b803881616080e1c0db67c3810100) (_J 19 (_C 2 1 (_V 5 0x141d101b080f01080804) (_V 12 0xafe1c039d0324080e67775c2980f50440e540c90203930fb4280e3810a4e038c15fc380e280a0d643881616080e1c0db67c3810100)) (_J 19 (_C 2 1 (_V 5 0x141d101b080f01080804) (_J 2 (_V 12 0x16c5d7039d0324080e67775c2980f50440e540c902039320aae80e3810a4e038c15fc380e285858203871a62d80e080db67c3810100) (_J 2 (_C 11 2 (_V 3 0x21e01050102) (_V 13 0x6481000e783ed0a03990455330e613245503950fb4280e4c4b60c038f14ce180e31b7b46038a16c5d70e21b9b8a03873240800e1044906c3810500)) (_V 10 0x3775c2980f50440e541920403920648100e40087b6039a04de5f0e2058582038715fc380e080db67c3810100)))) (_C 2 1 (_V 5 0x141d101b080f01080804) (_J 2 (_V 12 0x178ed9039d0324080e67775c2980f50440e540c902039323cef00e380414c038c15fc380e2858582038720aae80e080db67c3810100) (_J 2 (_C 11 2 (_V 3 0x21e01050102) (_C 10 (-4) (_C 3 6 (_V 6 0x281f202014120c0e141a0108) (_C 11 3 (_V 3 0x22101200105) (_J 3 (_V 3 0x22101040103) (_J 3 (_C 11 4 (_V 3 0x22201050103) (_V 13 0x3240800e883ed0a03990455330e613245503950fb4280e4c25b06038f0519f00e31b7b46038a178ed90e21b9b8a03871920400e1044906c3810500)) (_V 10 0x3775c2980f50440e541920403920648100e40087b6039a04de5f0e2058582038715fc380e0c0db67c3810100))))) (_V 13 0xc2bed80e7c04de5f0049eddd70a603d41103950648100e40e9b1d038f5f40940e3057f0e038a1616080e1d6c5d703869bcbe00e100db67c3810100))) (_V 10 0x3775c2980f50440e541920403920648100e40087b6039a04de5f0e2058582038715fc380e080db67c3810100))))))))))))))))))))))) (_V 13 0xc2bed80e70042e7d4049bddd70a603d41103950648100e40e9b1d038f5f40940e3057f0e03891616080e1d6c5d7038685cfa80e100db67c3810100))))) 25 ⟨⟨⟨⟨⟨bad,f10⟩,⟨f104,f108⟩⟩,⟨⟨f11.1,f11.2⟩,⟨f118,f13⟩⟩⟩,⟨⟨⟨f14,f15⟩,⟨f16,f19.1⟩⟩,⟨⟨f19.2,f20⟩,⟨f22.1,⟨f22.2,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,f36⟩,⟨f38,f4.1⟩⟩,⟨⟨f4.2,f6.1⟩,⟨f6.2,⟨f9,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f35 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 exact _go 32 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L (a%2))) (_B 3 (_L ρ) (_L τ))) (_B 6 (_B 5 (_L H) (_L y)) (_B 7 (_L i) (_L m)))) (_B 12 (_B 10 (_B 9 (_L t) (_L (ucQ 2 τ))) (_B 11 (_L ((a+y+ρ-2*τ)/2)) (_L (τ/2)))) (_B 14 (_B 13 (_L (a/2)) (_L (ρ/2))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L φ)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319071 (_s (_a (_m 8 _v0) (_m 20 _v2)) (_m 8 _v3))) (_m 1447432 _v4)) (_m 138968 _v5)) (_m 1440824 _v3)) (_m 1440824 _v9)) (_m 411664 _v16)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v1)) (_n 0))))) (_B 2 (_L (_p _v7)) (_L _cqfbf_9))) (_B 4 (_L _cqfbf_19) (_B 5 (_L _cqfbf_6) (_L _cqfbf_12)))) (_B 9 (_B 7 (_L _cqfbf_15) (_B 8 (_L _cqfbf_16) (_L (_p _v4)))) (_B 10 (_L _cqfbf_14) (_B 11 (_L (_p _v9)) (_L _cqfbf_8))))) (_B 18 (_B 15 (_B 13 (_L (_p _v5)) (_B 14 (_L _cqfbf_0) (_L _cqfbf_36))) (_B 16 (_L _cqfbf_37) (_B 17 (_L _cqfbf_10) (_L _cqfbf_11)))) (_B 21 (_B 19 (_L _cqfbf_47) (_B 20 (_L _cqfbf_38) (_L _cqfbf_7))) (_B 23 (_B 22 (_L _cqfbf_26) (_L _cqfbf_20)) (_B 24 (_L _cqfbf_21) (_L (_p _v1))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L _cqfbf_1) (_B 27 (_L _cqfbf_22) (_L _cqfbf_27))) (_B 29 (_L _cqfbf_4) (_B 30 (_L _cqfbf_2) (_L _cqfbf_5)))) (_B 34 (_B 32 (_L (_p _v0)) (_B 33 (_L (_p _v3)) (_L (_p _v6)))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 16 (-1) (_C 10 (-1) (_J 26 (_V 6 0x28230c1f201a1415140c0109) (_J 26 (_V 5 0x11f011d021a010c0108) (_J 26 (_V 6 0x20230c1f041a1015100c0109) (_J 26 (_V 6 0x8230c1f041a0415100c0109) (_J 26 (_V 8 0x2823101f041d081a1415100c01090408) (_J 26 (_V 8 0x1823101f041d081a0c15100c01090408) (_J 26 (_V 3 0x223011a0115) (_V 3 0x122011a0116)))))))) (_C 8 0 (_V 13 0xbe81280e930afb603a35b175c0e8b775c2a185cfa80e8093508039f5f40940e743d4110399615f6c0e5857f0e038a75569c0e200db67c3810100) (_J 18 (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) 1 (_C 5 0 (_J 15 (_J 19 (_V 12 0x79de603a6c2bed80e8d20fcb03a203775c0e850f6c003a03d41100e65857db03960e9b1d0e4d5fc38038a1debac0e2036d9f03810400) (_J 19 (_V 12 0x5c7ea03a6013e3bbc129407398f104a40455330e8463e9a03a0e731e20e793245503991f68500e5ca104f83936ded180e2844906c3810500) (_V 12 0x9350803a61d363a0e93775c2a185cfa80e803a6c7439e0f50440e6419204039704de5f0e4c57f0e038a077aeb0e200db67c3810100))) (_V 12 0x16390303a6c2bed80e8d20fcb03a203775c0e850f6c003a03d41100e65857db03960e9b1d0e3d5fc38038a1debac0e2036d9f03810400)) (_J 14 (_V 12 0x1fc67b03a6baff7c0e961210c03a40299850e8509086039e2df0cc0e704b60c039717f4b00e4805b49c2048e41f4a80e282923743810300) (_Z 14 38))) (_C 10 0 (_V 3 0x22601250115) (_C 13 (-1) (_C 0 3 (_V 12 0xe9b1d03a8c2bed80e996c5d703a2ddd70a86173ea03a00f50440e65857db03965f40940e3457f0e038a1616080e200db67c3810100) (_C 12 1 (_V 4 0x229012801190110) (_J 15 (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) 3 (_J 19 (_V 13 0x464680ea5b7b4603a7ddd70a843478403990648100e5c1616083930232340e4408619038f11ebb40e3057f0e038a36f68c0e1c0db67c3810100) (_J 19 (_V 12 0x6389ba04a9d0e5e40ea82d0fac3a1022fc008128146a34039749bcb80e4f1c4dd03910f40b40e3004773b6048a01fc54901220b2444c3810d00) (_V 12 0x9922a804a95fc60c0ea005c658e04aa1154cc0e85f685003972038590e4c04c9154049153a1c90e3c06ded18048a01b9b8a012211241b03811400))) (_C 10 1 (_V 3 0x22b012a0115) (_C 0 6 (_V 13 0x1ea0880ea526f2e03acc2bed80ead6c5d703a2ddd70a86173ea03a0615f6c0e583d41103915f40940e3457f0e038a1616080e200db67c3810100) (_J 14 (_V 11 0x4de5f0eb3775c2a10f50440e6419204039704de5f0e3c57f0e038e0c7c450e3457f0e038a1616080e200db67c3810100) (_J 19 (_V 12 0x5271d204ab5982e40e882998503a1b7c3300e66938e9039610405f0e4c87b60038fb038880e38041f4a8048ac806e40e20a48dd03810c00) (_J 19 (_V 12 0x615f6c04ab1f6d380e885a1f583a1018e26e812670afb6039610405f0e4d92622438f01ea27a0123808ee76c048a026efded12216488983811a00) (_V 12 0x31f11403ab1881680e882998503a1b7c3300e658f88a03960340130e4cc8b77c38ff13a040e38041f4a8048a010908601220a48dd03810c00))))))) (_V 13 0x43db000ea5b7b4603a61dd64c0e880ddd703a11b53900e64dbda3039621ed800e4442e7d438f2e7b2c0e355fc38038a15704c0e2036d9f03810400)))) (_V 13 0x74d8e80e9d3797c03a6ddd70a8443db003a00f50440e6419204039726f2f80e5093508038d15fc380e285858203883a6c740e180db67c3810100)))) (_J 18 (_J 14 (_Z 14 18) (_J 19 (_V 12 0x30afb603a3483f2c0e880ddd703a13d41100e65857db03960e9b1d0e4d0f6c003921e77980e395fc38038a1debac0e2036d9f03810400) (_J 19 (_V 12 0x30afb603a30fb69c0e882d0fac3a1c713740e65857db03963a6c740e4c0c931120492f513d00e3804773b6048a01ce63c41220b2444c3810d00) (_V 12 0x30afb603a341f71c0e881154cc3a14c91540e65857db039613797c0e4c0a743920492b824a00e39b7b46038a6e6e280e2044906c3810500)))) (_V 13 0xb0b0400e91b7b4603a303775c0e8561608039e3d41100e7064810039736f68c0e52da4e1039286d34c0e355fc38038a10b9f50e2436d9f03810400))))) (_J 15 (_J 18 (_C 0 0 (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_C 10 (-1) (_J 26 (_V 11 0xf50440e8c1920403a2ddd70a843d411039c15fc380e6813797c392021ed80e3057f0e038a1616080e200db67c3810100) (_J 26 (_V 5 0x11f011d021a010c0108) (_J 26 (_V 6 0x20250c1f041a10150112100c) (_J 26 (_V 6 0x8250c1f041a04150112100c) (_J 26 (_V 8 0x2825101f041d081a14150112100c0408) (_J 26 (_V 8 0x1825101f041d081a0c150112100c0408) (_J 26 (_Z 26 36) (_C 2 0 (_V 11 0x36f68c0e989531f03a30648100e8b775c2a10f50440e701e7798392021ed80e3057f0e038a1616080e200db67c3810100) (_J 27 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f3cef300e6c3d4110399021ed80e3057f0e038a1616080e200db67c3810100) (_J 27 (_V 5 0x11f011d021b010c0108) (_J 27 (_V 11 0x14295dc12984b60c03a20299850e85957ed039f2df0cc0e7079de6039b065c880e3107d2a038a4242180e202923743810300) (_J 27 (_V 4 0x426041f011b030c) (_J 27 (_V 12 0x1857db03a60648100e8b775c2a11f409a0e7c1e779839d0f50440e703cef3039b057f0e0e3457f0e038a1db3ee0e200db67c3810100) (_J 27 (_V 12 0x1ff5c103a60648100e8b775c2a14556180e7c3cef3039d0f50440e7079de6039b115aa40e3057f0e038a2551d40e200db67c3810100) (_J 27 (_Z 27 36) (_J 27 (_C 16 1 (_J 14 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 11 0x182f880e9d0b9f503a606d4e40e8f775c2a10f50440e7079de6039b1c58c00e3857f0e038a1616080e200db67c3810100)) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 10 (-2) (_C 3 2 (_V 6 0x126022a0229011f011a010c) (_C 11 1 (_V 3 0x22b012a0105) (_J 2 (_V 3 0x22b01040102) (_J 2 (_V 11 0x5f69840e8c1154cc3a14c91540e707da14039b16c5d70e4853386038d6ded180e2db9b8a03883240800e0844906c3810500) (_V 9 0x648100e9f775c2a10f50440e6413797c392021ed80e3058582038815fc380e080db67c3810100))))) (_J 14 (_V 11 0x648100e9d857db03a6ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 12 0x1920403a742e7d40e981b53903a33cef300ea7775c2a10f50440e7079de603941c58c00e3857f0e038a1616080e200db67c3810100))) (_V 10 0x1920403a70f50440e8c4de5f03a8ddd70a843d411039c021ed80e3057f0e038b1616080e200db67c3810100))) (_J 14 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 6 (_V 12 0x178ed903a60da9c80e9f775c2a11ce5940e7c219ba039d0f50440e700c902039b0648100e3857f0e038a1e7cf00e200db67c3810100) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 16 0 (_V 12 0x10b9f503a636a7200ea7775c2a10866e80e7c3cef3039d0f50440e7079de6039b0d1cf40e3857f0e038a2551d40e200db67c3810100) (_C 10 (-2) (_C 3 2 (_V 6 0x126022b022a011f011a010c) (_C 11 1 (_V 3 0x22c012b0105) (_J 2 (_V 3 0x22c01040102) (_J 2 (_C 11 2 (_V 3 0x22d01050102) (_C 2 2 (_V 5 0x823142e102d01120804) (_J 3 (_V 12 0x178ed903aeddd70a845842c039f0192040e743d411039c0324080e6e335028c15fc380e2c5ea03038820aae80e0c0db67c3810100) (_J 3 (_C 11 4 (_V 3 0x22f01050103) (_V 13 0x4e23580e8cc902003af0455330e841f685039d4c91540e703ed0a039b178ed90e480b009038c6ded180e2dd920f03881920400e1044906c3810500)) (_V 10 0x3d41103a30648100ea7775c2a10f50440e7013797c392021ed80e3058582038815fc380e0c0db67c3810100))))) (_V 10 0x3d41103a30648100ea7775c2a10f50440e7013797c392021ed80e3058582038815fc380e080db67c3810100))))) (_V 12 0x10b9f503a606d4e40e8cf3bcc03aa0648100ea7775c2a10f50440e7079de603941c58c00e3857f0e038a1616080e200db67c3810100))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-3) (_C 16 0 (_V 7 0x42a0229011f011d021b010c0108) (_V 10 0x3d41103a30648100ea84de5f03a8ddd70a843d411039c021ed80e3057f0e038b1616080e200db67c3810100)) (_V 11 0x42e7d40e981b53903a31e77980ea41920403a2ddd70a843d411039c1c58c00e3857f0e038a1616080e200db67c3810100))))))))))))))))))))) (_V 3 0x22501240114)) (_J 14 (_V 11 0xf50440e8c1920403a2ddd70a843d411039c04de5f0e4857f0e038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 11 0x36f68c0e9178ed903a31920400e880ddd703a13d41100e7042e7d43922e7b2c0e395fc38038a5858200e2036d9f03810400))) (_C 8 0 (_V 5 0x2240123011d010c0108) (_C 5 0 (_C 3 0 (_J 19 (_V 12 0x26796203a6349bd80e96addca03a42bf8700e881843843a155bb940e79acc7703991137a90e4c4373c038f99e5880e285ffd643810700) (_J 19 (_C 12 0 (_V 13 0x2c2c100e9c57f0e03a613f7300e94b0b0403a40648100e8b775c2a11616080e7895993039904de5f0e4858582039015fc380e280db67c3810100) (_C 13 (-1) (_C 8 1 (_V 8 0x282810290820081d0112080c08081407) (_V 12 0x57f0e03a6115aa40e9426f2f83a90648100e8b775c2a104de5f0e783d411039904de5f0e3c57f0e038a1137a90e200db67c3810100)) (_V 13 0xc2bed80ea13797c03a73cef300e981920403a2ddd70a845e8ad039826f2f80e44087b6038c15fc380e28585820388615f6c0e180db67c3810100))) (_V 12 0x9350803a51d363a0e901920403a2ddd70a86173ea03a00e9b1d0e783d411039904de5f0e4c57f0e038a077aeb0e200db67c3810100))) (_C 11 0 (_V 3 0x22701260105) (_J 27 (_Z 27 38) (_J 27 (_Z 27 36) (_J 27 (_V 5 0x4002a70c23141b01128004) (_J 27 (_V 6 0x10270c23051b01120f0c0804) (_J 27 (_V 5 0x82701250124011b0404) (_J 27 (_V 6 0x602714240c23141b01123004) (_J 27 (_J 19 (_V 12 0x21ed8003a71e77980e946481003a203775c0e85857db039b3d41100e643a6c7439357f0e00e2877aeb038843db000e1036d9f03810400) (_J 19 (_V 12 0x192622404a7f513d00e9546a3403a20b43eb0e85857db039bc713740e64e9b1d0393011dced8122807398f104880324c4481210b2444c3810d00) (_V 12 0x14e872404a7b824a00e947da1403a20455330e85857db039b4c91540e644de5f03936ded180e29b9b8a0388029d0e48121044906c3810500))) (_J 27 (_C 12 0 (_C 2 0 (_V 7 0x1028102714290819011208100804) (_J 2 (_V 12 0x68fd003a52c2c100e902a53803a35b175c0ea7775c2a11616080e7819204039b0f50440e6457f0e038b1a62d80e080db67c3810100) (_J 2 (_V 13 0x1028cb012a20cf1003a5dcdc500e901154cc3a16e6e280e787da14039bcdd7ac0e645b175c3928146580e41b7b46038b3240800e0844906c3810500) (_V 12 0xb0b0403a813f7300e94b0b0403a40648100e8b775c2a11616080e7895993039904de5f0e4858582039015fc380e080db67c3810100)))) (_C 2 0 (_J 19 (_V 12 0x54a7003a81356cc0ea7775c2a10648100e6c12ed903990585820e4c2a538039111ecd00e3010cc0038b11c9380e280db67c3810100) (_J 19 (_V 12 0xfe1e7804a76601000e95857db03a92bf8700e881843843a16b31dc0e649bcbe039399e5880e28043dcc8048801fc3cf012105ffd643810700) (_V 12 0x272a56804a7b824a00e94049079104a91f68500e881154cc3a14c91540e649bcbe03936ded180e29b9b8a038804e54ad0121044906c3810500))) (_J 19 (_V 12 0x9bcbe03a81920400ea7775c2a10648100e6c10a4e0398034c5b0e4c4de5f03910908340e3057f0e038b08e49c0e200db67c3810100) (_J 19 (_V 12 0x25751d83a81660b90e973d3be03a90299850e844b60c039b1cf96f0e600d316c3934aea3b0e4507d2a038b4c27290e202923743810300) (_V 12 0xeaf4683a80775930e953797c03a9ddd70a8419204039b0e0e490e62a37c2931d5e8d0e4457f0e038b1616080e200db67c3810100))))) (_C 12 0 (_C 2 0 (_V 7 0x1028102714290819011208100804) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 11 1 (_V 13 0x13f7300e94b0b0403a410dcf00e8de779803ab615f6c0ea41920403a2ddd70a8458582039e0f50440e6457f0e038a3cef300e140db67c3810100) (_J 2 (_V 3 0x22b01040102) (_J 2 (_C 11 2 (_V 3 0x22c01050102) (_C 13 0 (_V 8 0x1028282d102c08190112081014070804) (_C 10 (-5) (_J 26 (_Z 26 38) (_J 26 (_Z 26 36) (_J 26 (_V 6 0xc23202e041a10150112100c) (_J 26 (_V 6 0xc23082e041a04150112100c) (_J 26 (_V 7 0x8240c23282e081a141501120c0c) (_J 26 (_V 7 0x8240c23182e081a0c1501120c0c) (_J 26 (_V 3 0x22e011a0115) (_C 16 4 (_V 5 0x124022f022e011b011a) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 27 (_V 7 0x8240c230830282e141a01120c0c) (_C 11 3 (_V 7 0xc234031282e141a0112140c2005) (_V 14 0x3bed2003a87388180e97b241e03a43240800ec41154cc3a16e6e280e783ed0a039bc46b940e645e3b6439277da400e41b7b46038b1920400e1044906c3810500))))))))))) (_V 15 0xa104f80ea1d55a703a52c2c100e930afb603ae013797c012b01920403a2ddd70a8458582039e5fd2c00e65857db039450827c0e4057f0e038b9bcbe00e100db67c3810100)))) (_V 12 0xb0b0403a813f7300e94b0b0403a40648100e8b775c2a11616080e7895993039904de5f0e4858582039015fc380e080db67c3810100)))) (_V 13 0x25e4000ea05c6ce03a52f50180e904155d03aa0c90200ea7775c2a11616080e780c902039b2242440e644bc80039015fc380e2c0db67c3810100))) (_C 2 0 (_J 19 (_V 13 0x1b71d00ea06033603a9ddd70a8406481039d0324080e6c065d7039905ea030e4c36e3a03911834e00e301d5c2038b0ea5300e280db67c3810100) (_J 19 (_V 12 0xfe1e7804a76601000e95857db03a92bf8700e881843843a16b31dc0e649bcbe039399e5880e28043dcc8048801fc3cf012105ffd643810700) (_V 12 0x272a56804a7b824a00e94049079104a91f68500e881154cc3a14c91540e649bcbe03936ded180e29b9b8a038804e54ad0121044906c3810500))) (_J 19 (_V 13 0x26f2f80ea00c90203a40c90200ea7775c2a10324080e6c10a4e039804155d0e4c4de5f03910f50440e3057f0e038b05c0940e200db67c3810100) (_J 19 (_V 13 0x9dae8a0ea03d3e9c3a5096c180e93241ba03a90299850e8425b06039b20e6790e601055743934ed7450e4507d2a038b4e822f0e202923743810300) (_V 13 0x13d3fbe12a06613043a50fb4280e900615f6c04a90455330e843ed0a039b520e8b0e601055743939e9fdf0e45b7b46038b6e6e280e2044906c3810500))))))))))))))) (_C 10 0 (_J 14 (_V 6 0x282614250c2314150112200e) (_Z 14 37)) (_C 0 1 (_V 12 0xe9b1d03a7c2bed80e981920403a2ddd70a86173ea03a00f50440e65857db03945f40940e3457f0e038a1616080e200db67c3810100) (_C 12 0 (_V 4 0x228012701190110) (_J 14 (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) 2 (_V 12 0x16f86603a852eddc0e953245503a912d8300e880a66143a1126f2e0e48b7c330391bc76c80e3907d2a038a4242180e202923743810300) (_C 13 (-1) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 0 (_V 2 0x42b0112) (_V 10 0x87b603a513797c0eac1920403a2ddd70a843d411039915fc380e3857f0e038a1616080e200db67c3810100)) (_V 13 0x1ea0880ea05e8ad03a7021ed80e970afb603aa0648100e8b775c2a10f50440e44f3bcc038e15fc380e28585820388615f6c0e180db67c3810100))) (_Z 14 37)))))))) (_J 18 (_C 11 0 (_V 3 0x22301120105) (_J 27 (_Z 18 27) (_J 27 (_V 5 0x11f011d021b010c0108) (_J 27 (_V 5 0x4002a30c1f141b01098004) (_J 27 (_V 6 0x10230c1f051b0f0c01090804) (_J 27 (_V 7 0x1023011f011d021b010d01080804) (_J 27 (_V 8 0x6023161f0a1d141b0a0c01090a083004) (_J 27 (_J 14 (_Z 14 18) (_J 19 (_V 12 0x21ed8003a31920400e880ddd703a1615f6c0e6cf504403990e9b1d0e4c79de6038e57f0e00e2877aeb038843db000e1036d9f03810400) (_J 19 (_V 12 0x192622404a351a8d00e882d0fac3a1615f6c0e6f1c4dd03993a6c740e4fd44f4038e011dced8122807398f104880324c4481210b2444c3810d00) (_V 12 0x14e872404a31f68500e881154cc3a1615f6c0e6d32455039913797c0e4ee0928038e6ded180e29b9b8a0388029d0e48121044906c3810500)))) (_J 27 (_C 10 (-2) (_J 26 (_Z 18 26) (_J 26 (_V 5 0x11f011d021a010c0108) (_J 26 (_V 5 0x4002a30c1f141a01098004) (_J 26 (_V 6 0x10230c1f051a0f0c01090804) (_J 26 (_V 7 0x1023011f011d021a010d01080804) (_J 26 (_V 8 0x6023161f0a1d141a0a0c01090a083004) (_J 26 (_V 3 0x224011a0115) (_C 3 2 (_V 6 0x202528240c1f141a140c0109) (_C 11 1 (_V 3 0x22601250105) (_J 2 (_V 3 0x22601040102) (_J 2 (_J 14 (_Z 14 18) (_J 19 (_C 11 2 (_V 3 0x22701050102) (_V 12 0x8527003a70229140e8806eeb83a11ea0880e70299c3039b0937970e4c7ad40038c2bf8700e2c1d36d038810a4e00e101b6cf83810200)) (_J 19 (_V 11 0x648100e8b775c2a104de5f0e7029c79439904de5f0e4c31f11438e15fc380e2c92c4943884de5f00e080db67c3810100) (_V 11 0x648100e8b775c2a10e9b1d0e72d49c29904de5f0e4c58e40c38e15fc380e2c5858203889bcbe00e080db67c3810100)))) (_V 12 0x19204003a60455330e840fb69c39f1f68500e6d32455039916c5d70e3d647e7438d6e6e280e20c902003846ded180e0844906c3810500)))))))))))) (_J 14 (_Z 14 18) (_C 8 0 (_V 14 0x24de5c03a5c2bed80e90042e7d404a30648100e8b775c2a149bcb80e743d411039c615f6c0e50560f7038e15fc380e297f4b0038885cfa80e100db67c3810100) (_J 19 (_C 10 (-1) (_C 0 1 (_V 14 0xb0b0403a5c2bed80e90042e7d404a35fd2c00e9c1920403a2ddd70a8458582039e0f50440e71857db039475569c0e3857f0e038a85cfa80e100db67c3810100) (_J 26 (_Z 18 26) (_J 26 (_Z 26 37) (_J 26 (_V 5 0x4002a30c27141a01098004) (_J 26 (_V 6 0x10230c27051a0f0c01090804) (_J 26 (_V 5 0x1250823011a010e0404) (_J 26 (_V 6 0x142560230c27141a01093004) (_J 26 (_V 3 0x226011a0115) (_C 12 0 (_V 4 0x228012701190110) (_V 13 0xc90200e987a82203a80429380e9f775c2a10648100e6c19204039a04de5f0e4c3d41103911598540e3057f0e038b029c8c0e200db67c3810100)))))))))) (_V 12 0x30afb603a61920400e880ddd703a13d41100e65857db03940e9b1d0e4d0f6c003921e77980e395fc38038a1debac0e2036d9f03810400)) (_J 19 (_V 12 0x1f6d383a50455330e840fb69c39e1f68500e6d32455039916c5d70e4c04c2c3604925d0d440e39b7b46038aaed2060e2044906c3810500) (_V 12 0x74d8e83a50648100e8b775c2a10e9b1d0e783d411039904de5f0e4e173ea039224d4200e3857f0e038a077aeb0e200db67c3810100)))))) (_C 16 0 (_J 14 (_Z 14 18) (_J 19 (_V 13 0x7b8c800e928f08403a3ddd70a8481d49039d40ea480e6c3d4110399019f750e4c5f61e038e15fc380e28c0356038851e1080e100db67c3810100) (_J 19 (_V 13 0x3aa2380e928f08403a3ddd70a8440ea4839d2075240e6c3d4110399033eea0e4c5f61e038e15fc380e28c0356038851e1080e100db67c3810100) (_V 13 0x228d438129014e872404a30455330e86483c8839d01241e44126d32455039909bcbe0e4ee0928038e6ded180e280401f528488029d0e48121044906c3810500)))) (_C 10 (-2) (_J 26 (_Z 18 26) (_J 26 (_V 5 0x11f011d021a010c0108) (_J 26 (_V 5 0x4002a30c1f141a01098004) (_J 26 (_V 6 0x10230c1f051a0f0c01090804) (_J 26 (_V 7 0x1023011f011d021a010d01080804) (_J 26 (_V 8 0x6023161f0a1d141a0a0c01090a083004) (_J 26 (_V 3 0x225011a0115) (_C 3 2 (_V 6 0x202628250c1f141a140c0109) (_C 11 1 (_V 3 0x22701260105) (_J 2 (_V 3 0x22701040102) (_J 2 (_C 11 2 (_V 3 0x22801050102) (_C 2 2 (_J 14 (_Z 14 18) (_J 19 (_C 13 0 (_V 14 0x1fa0dc03aa3ca7e00ea3775c2a10192040e740c902039b0f50440e6417a80c39301f5d80e3c494d6038c15fc380e2cfd06e03871e53f00e100db67c3810100) (_C 10 (-5) (_V 13 0xd44b900eac060b9b004a90299850e8412d83039d096c180e6da8972039a2df0cc0e6446f824393150b800e3dce87a038c41f4a80e2c2923743810300) (_V 15 0x4ac1e80eadc6d3803aa542e000ea3775c2a10192040e740c902039b0f50440e649583d039424d4200e3857f0e038b17a80c0e20e369c03862a17000e100db67c3810100))) (_J 19 (_V 12 0xafe1c03a4615f6c0ea414b113c04a80610e10e85acc77039926f2f80e4d98040038e99e5880e2c043dcc804880296227812105ffd643810700) (_V 12 0x7da1403a401241e4412a42a99bf404a80455330e8532455039926f2f80e4ee0928038e6ded180e2db9b8a0388055337e8121044906c3810500)))) (_J 14 (_Z 14 18) (_J 3 (_V 12 0x178ed903a9ddd70a845842c039f0192040e743d411039c0324080e6e335028c15fc380e2c5ea03038820aae80e0c0db67c3810100) (_J 3 (_C 11 4 (_V 3 0x22a01050103) (_J 19 (_V 13 0x96c1800ea833fe643a1178e3c0e7796cff039c2f1c780e6cda51fc39310180c0e3ec9291038c0149c748122e221ae03884b60c00e10cdb1443810f00) (_J 19 (_V 13 0x259c85012ab6947f03a90610e10e842bf87039d6b31dc0e7057f0e039b1610b00e4cf9611038e99e5880e2f9f2990388012ce42812105ffd643810700) (_V 13 0x59e89f012a8776cd03a90455330e841f685039d4c91540e703ed0a039b1610b00e4dae4d3038e6ded180e2dd920f038802cf44f8121044906c3810500)))) (_V 12 0x3240803a9ddd70a8406481039d08cb690e700c902039b0684db0e6410557438f0bb3430e385ea03038815fc380e0c0db67c3810100)))))) (_J 14 (_Z 14 18) (_V 13 0x3240800e9c1154cc3a107da140e7457f35439c0fb4280e6cda51fc399178ed90e3d0fb19c38e76483c0e206481003846ded180e0844906c3810500))))))))))))) (_J 14 (_Z 14 18) (_C 8 0 (_V 14 0x1d363a03a6c2bed80e941920403a4010b9f50128f775c2a13a6c740e743d4110399615f6c0e5093508038e15fc380e294209f038885cfa80e100db67c3810100) (_J 19 (_C 0 1 (_V 14 0xb0b0403a6c2bed80e941920403a4010b9f50128d7f4b003a7ddd70a8458582039e0f50440e71857db039475569c0e3857f0e038a85cfa80e100db67c3810100) (_C 12 0 (_V 4 0x228012701190110) (_V 11 0x648100e907a82203a80429380e9f775c2a104de5f0e4c3d41103911598540e3057f0e038b029c8c0e200db67c3810100))) (_J 19 (_V 12 0x26f2f83a60648100e93775c2a104de5f0e783d411039904de5f0e4cdfa6e0392115aa40e3857f0e038a1fd2c60e200db67c3810100) (_V 12 0x74d8e83a60648100e93775c2a10e9b1d0e783d411039904de5f0e4e173ea039224d4200e3857f0e038a077aeb0e200db67c3810100)))))))))))))))) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 0 (_J 14 (_V 11 0x648100e8b775c2a10f50440e703d411039215fc380e38087b6038c15fc380e2813797c3891616080e200db67c3810100) (_V 12 0x15fc383a30648100e8b775c2a102bf870e743d411039c0c90bd0e4a82bc28e15fc380e2813797c38918d58f0e200db67c3810100)) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_C 10 (-1) (_J 26 (_V 11 0x648100e8b775c2a10f50440e7057f0e039a0f50440e48087b6038c15fc380e2813797c3891616080e200db67c3810100) (_J 26 (_V 5 0x11f011d021a010c0108) (_J 26 (_V 6 0x20250c1f041a1015100c0109) (_J 26 (_V 6 0x8250c1f041a0415100c0109) (_J 26 (_Z 26 35) (_J 26 (_V 8 0x1825101f041d081a0c15100c01090408) (_J 26 (_Z 26 36) (_C 2 0 (_V 11 0x36f68c0e981920403a2ddd70a843d411039c254c7c0e48087b6038c15fc380e281e77983891616080e200db67c3810100) (_J 27 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f3cef300e6c3d4110399021ed80e3057f0e038a1616080e200db67c3810100) (_J 27 (_V 5 0x11f011d021b010c0108) (_J 27 (_V 11 0x14295dc12984b60c03a20299850e85957ed039f2df0cc0e7079de6039b065c880e3107d2a038a4242180e202923743810300) (_J 27 (_V 4 0x426041f011b030c) (_J 27 (_Z 27 35) (_J 27 (_V 12 0x1ff5c103a60648100e8b775c2a14556180e7c3cef3039d0f50440e7079de6039b115aa40e3057f0e038a2551d40e200db67c3810100) (_J 27 (_Z 27 36) (_J 27 (_C 16 1 (_J 14 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 11 0x182f880e9d0b9f503a6ddd70a843d411039c1e77980e6c1b53903921c58c00e3857f0e038a1616080e200db67c3810100)) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 10 (-2) (_C 3 2 (_V 6 0x126022a0229011f011a010c) (_C 11 1 (_V 3 0x22b012a0105) (_J 2 (_V 3 0x22b01040102) (_J 2 (_J 14 (_Z 14 42) (_V 11 0x455330e8532455039c1f68500e6d7da61039214ce180e39b7b46038b16c5d70e25b9b8a03883240800e0844906c3810500)) (_V 10 0x1920403a7ddd70a843d411039c0f50440e48087b6038c04de5f0e2458582038815fc380e080db67c3810100))))) (_J 14 (_V 11 0x648100e9d857db03a6ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 12 0x1920403a742e7d40e98f3bcc03a9ddd70a843d411039c1e77980e501b53903921c58c00e3857f0e038a1616080e200db67c3810100))) (_V 10 0x1920403a713797c0ea3775c2a10f50440e703d4110392021ed80e3057f0e038b1616080e200db67c3810100))) (_J 14 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 6 (_V 12 0x1857db03a60f3bcc0e9c1920403a2ddd70a847d026839f079de60e743d411039c057f0e0e3857f0e038a1db3ee0e200db67c3810100) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 16 0 (_V 12 0x2f1db203a92173ea0e9f775c2a11ff5c10e743d411039c615f6c0e6ca71bdc3921dd6e90e3857f0e038a360bc90e200db67c3810100) (_C 10 (-2) (_C 3 2 (_V 6 0x126022b022a011f011a010c) (_C 11 1 (_V 3 0x22c012b0105) (_J 2 (_V 3 0x22c01040102) (_J 2 (_C 11 2 (_V 3 0x22d01050102) (_C 2 2 (_V 5 0x142e102d081201090804) (_J 3 (_V 12 0x178ed903aeddd70a845842c039f0192040e743d411039c0324080e6e335028c15fc380e2c5ea03038820aae80e0c0db67c3810100) (_J 3 (_C 11 4 (_V 3 0x22f01050103) (_V 13 0x3240800ebc1154cc3a107da140e7532455039c0fb4280e6d388d6039202c0240e31b7b46038b178ed90e25d920f03881920400e1044906c3810500)) (_V 10 0x1920403a9ddd70a843d411039c0f50440e48087b6038c04de5f0e2458582038815fc380e0c0db67c3810100))))) (_V 10 0x1920403a9ddd70a843d411039c0f50440e48087b6038c04de5f0e2458582038815fc380e080db67c3810100))))) (_V 12 0x10b9f503a63cef300ea81920403a9ddd70a843d411039c1e77980e501b53903921c58c00e3857f0e038a1616080e200db67c3810100))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-3) (_C 16 0 (_V 7 0x42a0229011f011d021b010c0108) (_V 10 0x1920403aa13797c0ea3775c2a10f50440e703d4110392021ed80e3057f0e038b1616080e200db67c3810100)) (_V 12 0x1857db03a92173ea0e9c1920403a2ddd70a8442e7d439e0f50440e7169dab43924e869f0e3857f0e038a055c130e200db67c3810100))))))))))))))))))))) (_V 3 0x22501240114)) (_J 14 (_V 11 0x648100e8b775c2a10f50440e703d411039215fc380e38087b6038c15fc380e2813797c3891616080e200db67c3810100) (_V 12 0x1857db03a42173ea0e8c1920403a2ddd70a8442e7d439e0f50440e7169dab43924e869f0e3857f0e038a055c130e200db67c3810100)))))) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 0 (_J 14 (_V 11 0x648100e8b775c2a10f50440e700f504438f15fc380e38087b6038c15fc380e2804293838906c5c40e200db67c3810100) (_V 12 0x57f0e03a31920400e880ddd703a10afe1c0e74f5044039c0c90bd0e3c0a0af038e57f0e00e281ba2fc3893113480e2036d9f03810400)) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-1) (_C 10 (-1) (_J 26 (_V 12 0x2648aa03a512d8300e880a66143a12df0cc0e72f1db2039a4c91540e554bb77038c41f4a80e2849bcb83894242180e202923743810300) (_J 26 (_V 5 0x11f011d021a010c0108) (_J 26 (_V 6 0x20250c1f041a1015100c0109) (_J 26 (_V 6 0x8250c1f041a0415100c0109) (_J 26 (_Z 26 35) (_J 26 (_V 8 0x1825101f041d081a0c15100c01090408) (_J 26 (_Z 26 36) (_C 2 0 (_J 27 (_V 12 0x2648aa03a512d8300e880a66143a12df0cc0e72f1db2039b4c91540e694bb77038c41f4a80e2849bcb83894242180e202923743810300) (_J 27 (_V 5 0x11f011d021b010c0108) (_J 27 (_V 6 0xc260e25011b071a070c0109) (_J 27 (_V 6 0xc260825011b041a070c0109) (_J 27 (_Z 27 35) (_J 27 (_V 8 0x50264025041d081b201a010f240c0509) (_J 27 (_Z 27 36) (_J 27 (_C 12 0 (_V 8 0x82710260825041a04190410040c0109) (_V 12 0x86e7803a70d0ebc0e981920403a2ddd70a840632b039810dcf00e4416160838f021ed80e30430c8038b0539180e280db67c3810100)) (_C 12 0 (_V 8 0x82710260825041a04190410040c0109) (_V 12 0x86e7803a70d0ebc0e981920403a2ddd70a840632b039810dcf00e4416160838f021ed80e30430c8038b0539180e280db67c3810100)))))))))) (_J 27 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f3cef300e6c3d4110399021ed80e3057f0e038a1616080e200db67c3810100) (_J 27 (_V 5 0x11f011d021b010c0108) (_J 27 (_V 11 0x14295dc12984b60c03a20299850e85957ed039f2df0cc0e7079de6039b065c880e3107d2a038a4242180e202923743810300) (_J 27 (_V 4 0x426041f011b030c) (_J 27 (_Z 27 35) (_J 27 (_V 12 0x1ff5c103a60648100e8b775c2a14556180e7c3cef3039d0f50440e7079de6039b115aa40e3057f0e038a2551d40e200db67c3810100) (_J 27 (_Z 27 36) (_J 27 (_C 16 1 (_J 14 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 11 0x182f880e9d0b9f503a6ddd70a8421ed8039c1e77980e6c1b53903991c58c00e3857f0e038a1616080e200db67c3810100)) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 10 (-2) (_C 3 2 (_V 6 0x126022a0229011f011a010c) (_C 11 1 (_V 3 0x22b012a0105) (_J 2 (_V 3 0x22b01040102) (_J 2 (_J 14 (_Z 14 42) (_C 11 2 (_V 3 0x22c01050102) (_V 12 0x1148a03a610a4e00eb3775c2a10f50440e7019204039b0456a90e3c10a4e038e15fc380e2c12ed903880852700e100db67c3810100))) (_V 10 0x1920403a7ddd70a843d411039c03d4110e3c087b6038c010a4e0e241b171038815fc380e080db67c3810100))))) (_J 14 (_V 11 0x648100e9d857db03a6ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 12 0x1920403a742e7d40e98f3bcc03a9ddd70a8421ed8039c06d4e40e6479de603941c58c00e3857f0e038a1616080e200db67c3810100))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-3) (_C 3 2 (_V 5 0x128082a0529031f050c) (_J 14 (_Z 14 42) (_C 11 1 (_V 3 0x22b012a0105) (_V 12 0x4155d03a8096c180e983240803abddd70a8419204039b0f50440e6410a4e038e15fc380e2c5858203880648100e100db67c3810100)))) (_J 14 (_V 11 0x648100e9d857db03a6ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_V 11 0x648100e9d0b9f503a61e77980ea7775c2a1087b600e701b53903991c58c00e3857f0e038a1616080e200db67c3810100))))) (_J 14 (_V 11 0x615f6c0e981920403a2ddd70a849bcbe039f0f50440e64f3bcc038e021ed80e3057f0e038a1616080e200db67c3810100) (_E (_s (_a _v8 (_m 4 _v3)) _v5) 6 (_V 12 0x3cef303a7615f6c0e981920403a2ddd70a847d026839f079de60e743d411039c057f0e0e3857f0e038a1db3ee0e200db67c3810100) (_E (_s (_a (_m 2 _v0) (_m 5 _v2)) (_m 2 _v3)) 1 (_C 16 0 (_V 12 0x1667c03a737b3f40e99343b803a9ddd70a8448231039d0f50440e70a6ade039b0fe9ec0e3857f0e038a281ecc0e200db67c3810100) (_C 10 (-2) (_C 3 2 (_V 6 0x126022b022a011f011a010c) (_C 11 1 (_V 3 0x22c012b0105) (_J 2 (_V 3 0x22c01040102) (_J 2 (_C 11 2 (_V 3 0x22d01050102) (_C 2 2 (_C 13 0 (_V 13 0x6e6e280ebcb0b0403ad0648100ea7775c2a10f50440e6416160838f021ed80e3057f0e038b021b9e0e24dcdc503871616080e100db67c3810100) (_C 10 (-5) (_V 13 0x38bc300ec193a1003aeddd70a8406481039d0324080e6c71786039a0f50440e6417a80c38f1ceaec0e3057f0e038b0542e00e240db67c3810100) (_V 15 0x4ac1e80ec1c6d3803af542e000eb7775c2a10192040e740c902039b0f50440e649583d039424d4200e3857f0e038b17a80c0e20e369c03862a17000e100db67c3810100))) (_J 3 (_V 12 0x178ed903aeddd70a845842c039f0192040e743d411039c0324080e6e335028c15fc380e2c5ea03038820aae80e0c0db67c3810100) (_J 3 (_C 11 4 (_V 3 0x22f01050103) (_V 13 0x3240800ebc1154cc3a107da140e7532455039c0fb4280e6c4e235838f02c0240e31b7b46038b0406030e24a093903881920400e1044906c3810500)) (_V 10 0x1920403a9ddd70a8410a4e039f0f50440e7013797c38f021ed80e300a723038815fc380e0c0db67c3810100))))) (_V 10 0x1920403a9ddd70a843d411039c03d4110e3c087b6038c010a4e0e241b171038815fc380e080db67c3810100))))) (_V 12 0x10b9f503a63cef300ea81920403a9ddd70a8421ed8039c06d4e40e6479de603941c58c00e3857f0e038a1616080e200db67c3810100))) (_E (_s (_a (_a _v0 _v5) _v2) (_m 2 _v3)) (-3) (_C 16 0 (_V 7 0x42a0229011f011d021b010c0108) (_C 10 (-2) (_J 2 (_C 11 1 (_V 7 0x126042c022b011f011a010c0205) (_V 3 0x22c01040102)) (_J 2 (_C 11 2 (_V 3 0x22c01050102) (_V 13 0xc9020a9825b0603ac12b07a0ea3775c2a10192040e740c902039b0f50440e66335028c15fc380e2c5ea03038804b60c0e100db67c3810100)) (_V 10 0x1920403aaddd70a843d411039c03d4110e3c087b6038c010a4e0e241b171038815fc380e080db67c3810100))) (_V 12 0x10b9f503a63cef300eac1920403aaddd70a8421ed8039c06d4e40e6479de603941c58c00e3857f0e038a1616080e200db67c3810100))) (_V 12 0x10b9f503a61b53900ea7775c2a10192040e7428359039c0324080e6c150b803991ac6bc0e3857f0e038a17a80c0e200db67c3810100))))))))))))))))))))) (_V 3 0x22501240114)) (_J 14 (_V 11 0x648100e8b775c2a10f50440e700f504438f15fc380e38087b6038c15fc380e2804293838906c5c40e200db67c3810100) (_J 18 (_C 0 0 (_V 12 0x169dab43a5615f6c0e9085cfa83a30648100e8b775c2a110b9f50e783d411039c4e869f0e3857f0e038a055c130e200db67c3810100) (_C 8 0 (_V 5 0x2260125011d010c0108) (_C 3 0 (_V 12 0x57f0e03a71616080e981920403a2ddd70a842c2c1039e0f50440e64086e7839202c2c10e3c23b0b038e15fc380e280db67c3810100) (_V 11 0x43db000e9d857db03a41920400e880ddd703a13d41100e643a6c7438f58e40c0e395fc38038a1debac0e2036d9f03810400)))) (_J 18 (_V 11 0x615f6c0e906481003a203775c0e84f5044039943db000e483a6c7438f58e40c0e395fc38038a1debac0e2036d9f03810400) (_V 12 0x1857db03a42173ea0e8c1920403a2ddd70a8442e7d439e0f50440e7169dab43924e869f0e3857f0e038a055c130e200db67c3810100)))))))) 34 ⟨⟨⟨⟨⟨bad,⟨f10,f104⟩⟩,⟨f108,⟨f11.1,f11.2⟩⟩⟩,⟨⟨f12.1,⟨f12.2,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩,⟨⟨⟨f19.1,⟨f19.2,f20⟩⟩,⟨f22,⟨f3.1,f3.2⟩⟩⟩,⟨⟨f30,⟨f31,f33.1⟩⟩,⟨⟨f33.2,f35⟩,⟨f36,f4.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f4.2,⟨f45,f48⟩⟩,⟨f5,⟨f6.1,f6.2⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uBYX {j:ℕ} (lev:j=0) :
 uAC6 ⟨319071,1447432,0,138968,-1440824,1440824,411664⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJK s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJL s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJM s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJN s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJO s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeFirst70
