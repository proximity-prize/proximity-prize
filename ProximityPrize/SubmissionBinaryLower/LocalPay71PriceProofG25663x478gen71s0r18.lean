import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r17
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofG25663x478gen71s0r18
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x478gen71s0r18 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:= pay71PriceProofG25663x478gen71s0r17 hp0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x478gen71s0r18

section ProofsPointG25663
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17645627 (.sub (.v 0) (.v 1))) (.mul 17815985 (.v 1))) (.mul (-16734801) (.v 2))) (.mul 3737169 (.v 3))) (.mul 10089815 (.sub (.v 4) (.v 5)))) (.mul (-13826383) (.v 6))) (.mul (-2833597) (.sub (.v 7) (.v 5)))) (.mul 150000050 (.v 8))) (.mul 251554 (.v 9))) (.mul 2078353 (.v 10))) (.mul 150000020 (.v 11))) (.mul 494514 (.v 12))) (.mul 115518 (.v 13))) (.mul 336326 (.v 14))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr16:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def Bfr17:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def Bfr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr20:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr21:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr22:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def Bfr23:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def Bfr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def Bfr25:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def Bfr26:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr27:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr28:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr29:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr30:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr31:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr32:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr33:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def Bfr34:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr36:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr38:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def Bfr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr41:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr42:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def Bfr43:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def Bfr44:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def Bfr45:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr46:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr47:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr49:FQ.R:=.le (.v 3) (.k 71)
private noncomputable def Bfr50:FQ.R:=.le (.v 9) (.k 999)
private noncomputable def Bfr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr52:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr54:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr55:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 256)
private noncomputable def Bfr56:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def Bfr57:FQ.R:=.le (.v 2) (.k 71)
private noncomputable def Bfr58:FQ.R:=.le (.v 6) (.k 999)
private noncomputable def Bfr59:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr60:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr61:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr62:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def Bfr63:FQ.R:=.le (.add (.k 999) (.k 1)) (.v 9)
private noncomputable def Bfr64:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def Bfr65:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr66:FQ.R:=.le (.add (.k 71) (.k 1)) (.v 3)
private noncomputable def Bfr67:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr68:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def Bfr70:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def Bfr71:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr72:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def Bfr73:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr74:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr75:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def Bfr76:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def Bfr77:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17645627 (.sub (.v 0) (.v 1))) (.mul 17815985 (.v 1))) (.mul (-16734801) (.v 2))) (.mul 3737169 (.v 3))) (.mul 10089815 (.sub (.v 4) (.v 5)))) (.mul (-13826383) (.v 6))) (.mul (-2833597) (.sub (.v 7) (.v 5)))) (.mul 150000050 (.v 8))) (.mul 27652916 (.v 6))) (.mul 251554 (.v 9))) (.mul 2078353 (.v 10))) (.mul (-5351489) (.v 16))) (.mul 150000020 (.v 11))) (.mul 494514 (.v 12))) (.mul 115518 (.v 13))) (.mul 336326 (.v 14))) (.k 0)
private noncomputable def Bfr78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr79:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 8)
private noncomputable def Bfr80:FQ.R:=.le (.k 256) (.v 16)
private noncomputable def Bfr81:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr82:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr83:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def Bfr84:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def Bfr85:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 255))
private noncomputable def Bfr86:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr87:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr88:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr89:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr90:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def Bfr91:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17645627 (.sub (.v 0) (.v 1))) (.mul 17815985 (.v 1))) (.mul (-16734801) (.v 2))) (.mul 3737169 (.v 3))) (.mul 10089815 (.sub (.v 4) (.v 5)))) (.mul (-13826383) (.v 6))) (.mul (-2833597) (.sub (.v 7) (.v 5)))) (.mul 150000050 (.v 8))) (.mul 27652916 (.v 6))) (.mul 251554 (.v 9))) (.mul 2078353 (.v 10))) (.mul (-5351489) (.v 15))) (.mul 150000020 (.v 11))) (.mul 494514 (.v 12))) (.mul 115518 (.v 13))) (.mul 336326 (.v 14))) (.k 0)
private noncomputable def Bfr92:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 8)
private noncomputable def Bfr93:FQ.R:=.le (.k 256) (.v 15)
private noncomputable def Bfr94:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def Bfr95:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr96:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def Bfr97:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr98:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 14)
private noncomputable def Bfr99:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr100:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def Bfr101:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr102:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr103:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr104:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr105:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def Bfr106:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def Bfr107:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def Bfr108:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr109:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def Bfr110:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr111:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def Bfr112:FQ.R:=.le (.mul 2 (.k 256)) (.v 12)
private noncomputable def Bfr113:FQ.R:=.le (.mul 2 (.k 256)) (.v 14)
private noncomputable def Bfr114:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def Bfr115:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def Bfr116:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def Bfr117:FQ.R:=.le (.mul 9 (.k 256)) (.v 14)
private noncomputable def Bfr118:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def Bfr119:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr120:FQ.R:=.eq (.v 15) (.k 256)
private noncomputable def Bfr121:FQ.R:=.le (.mul 4 (.k 256)) (.v 12)
private noncomputable def Bfr122:FQ.R:=.le (.mul 3 (.k 256)) (.v 13)
private noncomputable def Bfr123:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 12)
private noncomputable def Bfr124:FQ.R:=.le (.mul 2 (.k 256)) (.v 16)
private noncomputable def Bfr125:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def Bfr126:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr127:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def Bfr128:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 13)
private noncomputable def Bfr129:FQ.R:=.le (.mul 2 (.k 256)) (.v 15)
private noncomputable def Bfr130:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def Bfr131:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr132:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def Bfr133:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr134:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def Bfr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def Bfr137:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr138:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def Bfr139:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def Bfr140:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr141:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def Bfr142:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 256))
private noncomputable def Bfr144:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 114))
private noncomputable def Bfr145:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr146:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def Bfr147:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr148:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def Bfr149:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def Bfr150:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def Bfr151:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr152:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 115))
private noncomputable def Bfr153:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr154:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def Bfr155:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 256))
private noncomputable def Bfr157:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 115))
private noncomputable def Bfr158:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr159:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr160:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr161:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def Bfr162:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def Bfr163:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr164:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def Bfr165:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def Bfr167:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def Bfr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def Bfr169:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def Bfr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def Bfr171:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr172:FQ.R:=.le (.v 3) (.k 166)
private noncomputable def Bfr173:FQ.R:=.le (.add (.k 166) (.k 1)) (.v 3)
private noncomputable def Bfr174:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def Bfr175:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr176:FQ.R:=.eq (.v 16) (.k 256)
private noncomputable def Bfr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def Bfr178:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def Bfr179:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr180:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr181:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def Bfr182:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def Bfr183:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def Bfr184:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def Bfr185:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def Bfr186:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def Bfr187:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 17)))
private noncomputable def Bfr188:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr189:FQ.R:=.le (.sub (.v 15) (.v 17)) (.mul 2 (.k 0))
private noncomputable def Bfr190:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def Bfr191:FQ.R:=.le (.v 9) (.k 824)
private noncomputable def Bfr192:FQ.R:=.le (.sub (.v 15) (.v 17)) (.v 15)
private noncomputable def Bfr193:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 17))
private noncomputable def Bfr194:FQ.R:=.le (.add (.k 824) (.k 1)) (.v 9)
private noncomputable def Bfr195:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr196:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr197:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr198:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def Bfr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 256))
private noncomputable def Bfr200:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr201:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr202:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def Bfr203:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr204:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr205:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr206:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def Bfr207:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr208:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr210:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr211:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def Bfr212:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr213:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr214:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr215:FQ.R:=.eq (.v 16) (.mul 2 (.k 256))
private noncomputable def Bfr216:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def Bfr217:FQ.R:=.eq (.v 16) (.mul 3 (.k 256))
private noncomputable def Bfr218:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def Bfr219:FQ.R:=.le (.mul 4 (.k 256)) (.v 16)
private noncomputable def Bfr220:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def Bfr221:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17730337 (.sub (.v 0) (.v 1))) (.mul 17787734 (.v 1))) (.mul (-16708074) (.v 2))) (.mul 3629808 (.v 3))) (.mul 10175181 (.sub (.v 4) (.v 5)))) (.mul (-13804390) (.v 6))) (.mul (-2802598) (.sub (.v 7) (.v 5)))) (.mul 386645 (.v 8))) (.mul 251154 (.v 9))) (.mul 2211314 (.v 10))) (.mul 20 (.v 11))) (.mul 506365 (.v 12))) (.mul 96331 (.v 13))) (.mul 335045 (.v 14))) (.k 0)
private noncomputable def Bfr222:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17730337 (.sub (.v 0) (.v 1))) (.mul 17787734 (.v 1))) (.mul (-16708074) (.v 2))) (.mul 3629808 (.v 3))) (.mul 10175181 (.sub (.v 4) (.v 5)))) (.mul (-13804390) (.v 6))) (.mul (-2802598) (.sub (.v 7) (.v 5)))) (.mul 386645 (.v 8))) (.mul 50 (.v 6))) (.mul 251154 (.v 9))) (.mul 2211314 (.v 10))) (.mul (-5329808) (.v 16))) (.mul 20 (.v 11))) (.mul 506365 (.v 12))) (.mul 96331 (.v 13))) (.mul 335045 (.v 14))) (.k 0)
private noncomputable def Bfr223:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17730337 (.sub (.v 0) (.v 1))) (.mul 17787734 (.v 1))) (.mul (-16708074) (.v 2))) (.mul 3629808 (.v 3))) (.mul 10175181 (.sub (.v 4) (.v 5)))) (.mul (-13804390) (.v 6))) (.mul (-2802598) (.sub (.v 7) (.v 5)))) (.mul 386645 (.v 8))) (.mul 50 (.v 6))) (.mul 251154 (.v 9))) (.mul 2211314 (.v 10))) (.mul (-5329808) (.v 15))) (.mul 20 (.v 11))) (.mul 506365 (.v 12))) (.mul 96331 (.v 13))) (.mul 335045 (.v 14))) (.k 0)
private noncomputable def Bfr224:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 256 (.neg (.k 49)))
private noncomputable def Bfr225:FQ.R:=.le (.mul 256 (.add (.neg (.k 49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr226:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr227:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr228:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr229:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr230:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr231:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr232:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr233:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr234:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def Bfr235:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def Bfr236:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def Bfr237:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def Bfr238:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def Bfr239:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def Bfr240:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def Bfr241:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def Bfr242:FQ.R:=.le (.sub (.v 6) (.v 8)) (.v 6)
private noncomputable def Bfr243:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 8))
private noncomputable def Bfr244:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def Bfr245:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 0)
private noncomputable def Bfr246:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 89))
private noncomputable def Bfr247:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def Bfr248:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def Bfr249:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 256))
private noncomputable def Bfr250:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def Bfr251:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr252:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def Bfr253:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def Bfr254:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr255:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def Bfr256:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def Bfr257:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 6 (.k 256))
private noncomputable def Bfr258:FQ.R:=.le (.v 1) (.k 213)
private noncomputable def Bfr259:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr260:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def Bfr261:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def Bfr262:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def Bfr263:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def Bfr264:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr265:FQ.R:=.eq (.v 5) (.mul 2 (.k 256))
private noncomputable def Bfr266:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr267:FQ.R:=.le (.v 2) (.k 341)
private noncomputable def Bfr268:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def Bfr269:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def Bfr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def Bfr271:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr46,Bfr47],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr230,Bfr47,Bfr231],[1,1,1]⟩,⟨[Bfr230,Bfr245,Bfr246],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr247,Bfr248,Bfr249,Bfr250,Bfr251,Bfr252],[12,(-6),1,(-6),2,10]⟩]
private theorem Bfrk2:FQ.allOk 5 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr153,Bfr154,Bfr155,Bfr156,Bfr157,Bfr158,Bfr159],[10,12,(-6),1,10,(-6),2]⟩,⟨[Bfr207,Bfr2,Bfr208,Bfr209,Bfr59,Bfr210],[2,1,1,1,(-3),1]⟩,⟨[Bfr153,Bfr154,Bfr155,Bfr156,Bfr158,Bfr159,Bfr157],[10,12,(-6),1,(-6),2,10]⟩,⟨[Bfr19,Bfr20,Bfr3,Bfr131,Bfr236,Bfr239,Bfr240],[28,12,4,4,(-1),4,12]⟩,⟨[Bfr207,Bfr3,Bfr54,Bfr21,Bfr154,Bfr254,Bfr255],[5,3,3,3,4,1,6]⟩,⟨[Bfr207,Bfr21,Bfr254,Bfr265,Bfr266,Bfr201,Bfr267],[7,6,2,(-8),3,3,12]⟩]
private theorem Bfrk3:FQ.allOk 6 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr3,Bfr54,Bfr7,Bfr178,Bfr179,Bfr180,Bfr181,Bfr182],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr7,Bfr179,Bfr180,Bfr256,Bfr257,Bfr181,Bfr258,Bfr46],[4,8,28,24,(-9),8,36,24]⟩]
private theorem Bfrk4:FQ.allOk 7 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr7,Bfr19,Bfr20,Bfr3,Bfr41,Bfr42,Bfr43,Bfr44,Bfr45],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[Bfr21,Bfr54,Bfr55,Bfr56,Bfr57,Bfr58,Bfr59,Bfr60,Bfr61],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[Bfr19,Bfr20,Bfr18,Bfr3,Bfr131,Bfr132,Bfr133,Bfr134,Bfr135],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr19,Bfr20,Bfr18,Bfr3,Bfr131,Bfr132,Bfr133,Bfr134,Bfr136],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr195,Bfr196,Bfr197,Bfr198,Bfr199,Bfr200,Bfr201,Bfr202],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr19,Bfr18,Bfr3,Bfr131,Bfr132,Bfr134,Bfr236,Bfr237,Bfr46],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[Bfr19,Bfr20,Bfr18,Bfr3,Bfr131,Bfr132,Bfr134,Bfr236,Bfr238],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr19,Bfr20,Bfr3,Bfr131,Bfr132,Bfr134,Bfr236,Bfr237,Bfr244],[14,6,2,2,12,(-6),1,10,6]⟩]
private theorem Bfrk5:FQ.allOk 8 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr68,Bfr19,Bfr20,Bfr140,Bfr3,Bfr41,Bfr141,Bfr142,Bfr143,Bfr144],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr19,Bfr140,Bfr3,Bfr41,Bfr141,Bfr145,Bfr142,Bfr143,Bfr146,Bfr147],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[Bfr19,Bfr20,Bfr3,Bfr131,Bfr242,Bfr132,Bfr134,Bfr236,Bfr237,Bfr243],[14,6,2,2,6,12,(-6),1,10,6]⟩]
private theorem Bfrk6:FQ.allOk 9 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15],[2,300000100,11230555,340716,300000040,503108,4156706,3592067,10917965,3593269,13141532,1202,(-7473136),989028,231036,672652]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr31,Bfr9,Bfr24,Bfr25,Bfr63,Bfr64],[4,600000200,1978056,462072,17391200,79471968,681432,600000080,8313412,29024872,8889460,29024872,2833597,1345304,1006216,26283064]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr20,Bfr3,Bfr4,Bfr68,Bfr28,Bfr30,Bfr9,Bfr10,Bfr69,Bfr70],[12,1800000600,5934168,1386216,7212,214468112,83438108,2044296,1800000240,44163792,791052,1006216,26701656,139222152,(-21273667),4035912]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr20,Bfr3,Bfr4,Bfr68,Bfr28,Bfr30,Bfr9,Bfr10,Bfr71,Bfr72],[12,1800000600,5934168,1386216,7212,214468112,83438108,2044296,1800000240,44163792,791052,1006216,26701656,139222152,21273667,4035912]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr28,Bfr73,Bfr31,Bfr74,Bfr11,Bfr75,Bfr76],[4,600000200,1978056,462072,16136360,54443744,681432,600000080,1006216,8313412,12398048,39169172,13885016,29024872,6053903,1345304]⟩,⟨[Bfr221,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15],[1,386645,5846979,57397,20,251154,2211314,1921032,5450353,1921631,6432406,599,(-3629209),506365,96331,335045]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr31,Bfr9,Bfr24,Bfr25,Bfr63,Bfr64],[2,773290,1012730,192662,8937798,39386490,114794,40,4422628,14745166,3925816,14745166,1401299,670090,502308,12864812]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr20,Bfr3,Bfr4,Bfr68,Bfr28,Bfr30,Bfr9,Bfr10,Bfr69,Bfr70],[1,386645,506365,96331,599,17603343,6701439,57397,20,3274029,202082,83718,2349503,11455486,(-1744632),335045]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr20,Bfr3,Bfr4,Bfr68,Bfr28,Bfr30,Bfr9,Bfr10,Bfr71,Bfr72],[1,386645,506365,96331,599,17603343,6701439,57397,20,3274029,202082,83718,2349503,11455486,1744632,335045]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr73,Bfr31,Bfr11,Bfr75,Bfr76],[4,1546580,2025460,385324,6958336,59317348,4872856,4643268,80,1004616,8845256,11799820,48259224,34133600,6154641,1340180]⟩]
private theorem Bfrk7:FQ.allOk 15 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr20,Bfr21,Bfr3,Bfr4,Bfr22,Bfr23,Bfr9,Bfr10,Bfr24,Bfr25,Bfr26],[36,5400001800,17802504,4158648,143978014,716694598,61374598,87188534,6132888,5400000720,4899238,25682768,71304242,544740792,(-85000057),12107736,4156706]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr27,Bfr28,Bfr29,Bfr30,Bfr31,Bfr9,Bfr24,Bfr25,Bfr32,Bfr33],[12,1800000600,5934168,1386216,55776832,2044296,1800000240,139222152,18773268,8199360,1006216,139214940,26701656,(-56079205),4035912,17982216,139222152]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr2,Bfr19,Bfr3,Bfr4,Bfr27,Bfr6,Bfr28,Bfr9,Bfr10,Bfr34,Bfr24,Bfr25,Bfr35],[4,600000200,1978056,462072,8075668,28578620,681432,600000080,5031080,2701528,5611884,8900552,43889440,12580104,(-8768249),1345304,503108]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr27,Bfr6,Bfr7,Bfr9,Bfr10,Bfr24,Bfr25,Bfr37],[4,600000200,1978056,462072,7544216,18137828,23552348,681432,600000080,15093240,8313412,29024872,29024872,16220904,(-8768249),1345304,503108]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr19,Bfr21,Bfr3,Bfr4,Bfr38,Bfr28,Bfr8,Bfr10,Bfr24,Bfr25,Bfr32,Bfr39,Bfr40],[4,600000200,1978056,462072,15813404,2404,681432,600000080,3338020,10474602,8075668,41376304,(-8768249),1345304,2161190,7546620,503108]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr3,Bfr4,Bfr27,Bfr38,Bfr28,Bfr24,Bfr25,Bfr32,Bfr48,Bfr49,Bfr50,Bfr51,Bfr52],[244,36600012200,120661416,28186392,41567352,36600004880,2823300320,3197181182,885258596,(-709431933),82063544,378140464,35291254,514208336,9203332,4083291444,2132489070]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr3,Bfr4,Bfr27,Bfr28,Bfr31,Bfr24,Bfr25,Bfr32,Bfr48,Bfr49,Bfr50,Bfr51,Bfr53],[508,76200025400,251213112,58683144,86541864,76200010160,10071043200,1843079372,6394362364,(-2787334181),170853608,787276048,125888040,4215333272,123986648,2106916544,1168397944]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr27,Bfr6,Bfr7,Bfr31,Bfr9,Bfr24,Bfr25,Bfr48,Bfr62],[4,600000200,1978056,462072,4813500,38217112,681432,600000080,40248640,8313412,8900552,29013780,18962712,(-9744103),1345304,503108,3903416]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr31,Bfr9,Bfr24,Bfr25,Bfr48,Bfr65,Bfr66],[108,16200005400,53407512,12475944,150088820,1877083464,18398664,16200002160,224462124,240314904,783372060,511993224,79022659,36323208,1509324,8049728,1102066968]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr27,Bfr6,Bfr7,Bfr31,Bfr9,Bfr10,Bfr24,Bfr25,Bfr67],[4,600000200,1978056,462072,10972244,24771960,681432,600000080,35217560,8313412,8900552,16696292,18962712,6158744,(-8768249),1345304,503108]⟩,⟨[Bfr91,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr68,Bfr28,Bfr92,Bfr93,Bfr81,Bfr24,Bfr72,Bfr94],[12,5934168,1386216,70233040,115226008,28327360,26283064,1800000240,3018648,37194144,24940236,1800000600,1962498092,95685356,1930025,4035912,113357680]⟩,⟨[Bfr91,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr5,Bfr28,Bfr29,Bfr92,Bfr93,Bfr81,Bfr95,Bfr96,Bfr97,Bfr98],[2,989028,231036,16809403,36278768,3626099,300000040,503108,4156706,6199024,300000100,307094941,14129046,3285383,17797819,2243849,672652]⟩,⟨[Bfr91,Bfr1,Bfr18,Bfr2,Bfr21,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr119,Bfr81,Bfr104,Bfr120,Bfr121,Bfr122,Bfr117],[6,900000300,35116520,92523190,34910186,12233655,11211507,900000120,1509324,12470118,21768654,47842678,1930025,32108934,2967084,693108,2017956]⟩,⟨[Bfr91,Bfr1,Bfr16,Bfr17,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr120,Bfr148,Bfr149,Bfr150,Bfr151,Bfr152,Bfr51],[12,1800000600,5934168,1386216,132898332,28327360,26283064,1800000240,3018648,24940236,64217868,1930025,4035912,279276076,87074616,165918396,95685356]⟩,⟨[Bfr91,Bfr1,Bfr16,Bfr17,Bfr19,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr81,Bfr120,Bfr148,Bfr149,Bfr151,Bfr160,Bfr161],[1,150000050,494514,115518,101168895,19534547,19364189,150000020,251554,2078353,40446940,5351489,(-4132648),336326,7256218,26620407,51521801]⟩,⟨[Bfr91,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr81,Bfr120,Bfr148,Bfr149,Bfr151,Bfr160,Bfr162],[4,600000200,1978056,462072,17391800,137521712,681432,600000080,1006216,8313412,66939204,21405956,2833597,1345304,29024872,29024872,26283064]⟩,⟨[Bfr91,Bfr1,Bfr16,Bfr19,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr81,Bfr120,Bfr168,Bfr14,Bfr169,Bfr171,Bfr151,Bfr172],[1,150000050,494514,101168895,19534547,19364189,150000020,251554,2078353,40446940,5351489,(-4132648),115518,336326,26620407,7256218,51521801]⟩,⟨[Bfr91,Bfr1,Bfr16,Bfr18,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr81,Bfr120,Bfr168,Bfr14,Bfr169,Bfr171,Bfr151,Bfr173],[4,600000200,1978056,17391800,137521712,681432,600000080,1006216,8313412,66939204,21405956,2833597,462072,1345304,29024872,29024872,26283064]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr19,Bfr21,Bfr3,Bfr4,Bfr22,Bfr23,Bfr31,Bfr9,Bfr10,Bfr34,Bfr24,Bfr25,Bfr26],[18,6959610,9114570,1733958,154223904,43994747,1033146,360,2309458,13366028,28622776,35247635,171242581,104933063,(-43066192),6030810,2211314]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr27,Bfr28,Bfr29,Bfr30,Bfr31,Bfr9,Bfr24,Bfr25,Bfr32,Bfr33],[2,773290,1012730,192662,9506896,114794,40,22910972,3124012,1108362,167436,22909774,4699006,(-9217007),670090,2719848,22910972]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr19,Bfr21,Bfr3,Bfr4,Bfr27,Bfr28,Bfr10,Bfr24,Bfr25,Bfr32,Bfr35],[2,773290,1012730,192662,1581042,4512774,17428876,4699006,114794,40,2511540,7372583,27934052,(-4326444),670090,2949955,251154]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr27,Bfr6,Bfr7,Bfr9,Bfr10,Bfr24,Bfr25,Bfr37],[1,386645,506365,96331,1883056,4767927,5878824,57397,20,3767310,2211314,7372583,7372583,3920866,(-2163222),335045,125577]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr2,Bfr19,Bfr86,Bfr3,Bfr4,Bfr38,Bfr28,Bfr10,Bfr24,Bfr25,Bfr32,Bfr39,Bfr40],[2,773290,1012730,192662,4510378,7387508,2396,114794,40,5951182,7372583,20401828,(-4326444),670090,2949955,3766112,251154]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr3,Bfr4,Bfr27,Bfr38,Bfr28,Bfr24,Bfr25,Bfr32,Bfr48,Bfr49,Bfr50,Bfr51,Bfr52],[122,47170690,61776530,11752382,7002434,2440,1418426960,1595483895,449727563,(-357779186),40875490,179947255,17730337,279066688,4819886,2038385028,1050635509]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr3,Bfr4,Bfr27,Bfr28,Bfr31,Bfr24,Bfr25,Bfr32,Bfr48,Bfr49,Bfr50,Bfr51,Bfr53],[254,98207830,128616710,24468074,14578838,5080,5045556320,936318041,3190967790,(-1398771377),85101430,374644285,63069454,2150336116,62345792,1052883006,611247002]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr27,Bfr6,Bfr7,Bfr31,Bfr9,Bfr24,Bfr25,Bfr48,Bfr62],[2,773290,1012730,192662,2658948,18791862,114794,40,20092320,4422628,4699006,13971976,9722086,(-4877551),670090,251154,2204428]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr31,Bfr9,Bfr24,Bfr25,Bfr48,Bfr65,Bfr66],[2,773290,1012730,192662,3031028,34419222,114794,40,4422628,4699006,13971976,9722086,1447809,670090,27906,148832,20120372]⟩,⟨[Bfr221,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr27,Bfr6,Bfr7,Bfr31,Bfr9,Bfr10,Bfr24,Bfr25,Bfr67],[1,386645,506365,96331,2738800,6423723,57397,20,8790390,2211314,2349503,4167336,4861043,1409326,(-2163222),335045,125577]⟩,⟨[Bfr223,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr3,Bfr4,Bfr6,Bfr7,Bfr73,Bfr82,Bfr83,Bfr87,Bfr120,Bfr224],[2,773290,1012730,192662,22909674,20013270,33416148,114794,40,404164,6156574,22910972,167436,670090,4699006,10659616,228209]⟩,⟨[Bfr223,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr29,Bfr92,Bfr93,Bfr24,Bfr72,Bfr94],[3,1519095,288993,41413020,20888371,15544733,6604597,6432406,60,753462,6633942,8849865,1159935,42270821,493847,1005135,28550155]⟩,⟨[Bfr223,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr29,Bfr92,Bfr96,Bfr100,Bfr97,Bfr98],[3,1519095,288993,27692354,49438526,15544733,6604597,6432406,60,753462,6633942,8849865,1159935,14829489,13720666,2521558,1005135]⟩,⟨[Bfr223,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr38,Bfr28,Bfr73,Bfr8,Bfr226,Bfr120,Bfr121,Bfr122,Bfr117,Bfr51,Bfr227],[1,386645,14780382,57397,20,251154,10855034,2211314,649,2949306,(-3629159),5329808,506365,96331,335045,16708074,6431757]⟩]
private theorem Bfrk8:FQ.allOk 16 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr223,Bfr1,Bfr36,Bfr19,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr104,Bfr120,Bfr121,Bfr122,Bfr117,Bfr228,Bfr151,Bfr46],[2,773290,27608680,21803808,3744602,3629808,40,502308,4422628,10175181,10659616,1012730,192662,670090,28550155,14745166,5954293]⟩,⟨[Bfr223,Bfr1,Bfr36,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr38,Bfr104,Bfr120,Bfr121,Bfr122,Bfr117,Bfr51,Bfr151,Bfr229],[3,1159935,12862865,5616903,5444712,60,753462,6633942,28550155,987694,15989424,1519095,288993,1005135,24394598,22117749,33893793]⟩,⟨[Bfr223,Bfr1,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr73,Bfr119,Bfr226,Bfr120,Bfr121,Bfr122,Bfr117,Bfr51,Bfr165,Bfr163],[1,386645,13804340,3925348,57397,20,251154,6432406,7372583,2802598,5329808,506365,96331,335045,16708074,13804989,2211314]⟩,⟨[Bfr223,Bfr1,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr104,Bfr120,Bfr121,Bfr122,Bfr117,Bfr232,Bfr151,Bfr233],[3,1159935,12862865,33893793,5616903,5444712,60,753462,6633942,987694,15989424,1519095,288993,1005135,24394598,22117749,28550155]⟩,⟨[Bfr223,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr120,Bfr148,Bfr149,Bfr150,Bfr51,Bfr151],[3,1159935,1519095,288993,41413020,33893793,6604597,6432406,60,753462,6633942,15989424,493847,1005135,28550155,24394598,22117749]⟩,⟨[Bfr223,Bfr1,Bfr16,Bfr36,Bfr20,Bfr3,Bfr4,Bfr5,Bfr6,Bfr120,Bfr168,Bfr14,Bfr169,Bfr229,Bfr239,Bfr151,Bfr241],[2,773290,1012730,27608680,33416148,114794,40,502308,4422628,10659616,1401299,192662,670090,68876822,14745166,14745166,12864812]⟩,⟨[Bfr223,Bfr1,Bfr16,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr120,Bfr168,Bfr14,Bfr169,Bfr51,Bfr151,Bfr171],[3,1159935,1519095,12862865,33893793,6604597,6432406,60,753462,6633942,15989424,493847,288993,1005135,24394598,22117749,28550155]⟩]
private theorem Bfrk9:FQ.allOk 16 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr77,Bfr16,Bfr17,Bfr36,Bfr78,Bfr3,Bfr4,Bfr6,Bfr22,Bfr23,Bfr73,Bfr79,Bfr80,Bfr81,Bfr82,Bfr83,Bfr84,Bfr85],[8,3956112,924144,97484681,25291161,1362864,1200000160,11920448,1424135,1424135,56130527,1200000400,1392496630,132454273,196099,2690608,117654071,77066807]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr18,Bfr2,Bfr86,Bfr3,Bfr4,Bfr6,Bfr22,Bfr7,Bfr73,Bfr79,Bfr80,Bfr81,Bfr82,Bfr83,Bfr87],[8,3956112,924144,18745255,119078206,1424135,1362864,1200000160,11920448,1424135,21018756,81421688,1200000400,1157188488,133878408,196099,2690608,40587264]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr79,Bfr80,Bfr89,Bfr83,Bfr90],[12,5934168,1386216,165918396,64883724,24025660,38989736,50998896,48954600,1800000240,3018648,24940236,29024872,1800000600,1871811948,1158057,4035912,68014608]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr79,Bfr80,Bfr24,Bfr72,Bfr90],[12,5934168,1386216,165918396,64883724,24025660,38989736,50998896,48954600,1800000240,3018648,24940236,29024872,1800000600,1871811948,13265793,4035912,68014608]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr22,Bfr28,Bfr29,Bfr23,Bfr79,Bfr80,Bfr81,Bfr99,Bfr100,Bfr101,Bfr102,Bfr25],[4,1978056,462072,95943400,681432,600000080,1006216,8313412,9379400,1006216,600000200,603353012,56553588,24758768,241240,38357656,5749601,1345304]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr22,Bfr28,Bfr29,Bfr23,Bfr79,Bfr80,Bfr81,Bfr99,Bfr100,Bfr101,Bfr103,Bfr72],[4,1978056,462072,95943400,681432,600000080,1006216,8313412,9379400,1006216,600000200,603353012,56553588,24758768,241240,38357656,5749601,1345304]⟩,⟨[Bfr91,Bfr1,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr29,Bfr93,Bfr81,Bfr104,Bfr13,Bfr105,Bfr109,Bfr107,Bfr110],[6,900000300,53713592,39015932,12233655,11211507,900000120,1509324,12470118,18597072,81248746,29245606,1930025,2967084,693108,28339420,2017956,28339420]⟩,⟨[Bfr91,Bfr1,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr29,Bfr93,Bfr81,Bfr104,Bfr114,Bfr112,Bfr14,Bfr113,Bfr110],[6,900000300,53713592,39015932,12233655,11211507,900000120,1509324,12470118,18597072,81248746,29245606,1930025,28339420,2967084,693108,2017956,28339420]⟩,⟨[Bfr91,Bfr1,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr29,Bfr93,Bfr81,Bfr104,Bfr118,Bfr112,Bfr116,Bfr117,Bfr110],[6,900000300,53713592,39015932,12233655,11211507,900000120,1509324,12470118,18597072,81248746,29245606,1930025,28339420,2967084,693108,2017956,28339420]⟩,⟨[Bfr91,Bfr18,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr73,Bfr119,Bfr92,Bfr81,Bfr104,Bfr126,Bfr127,Bfr128,Bfr129,Bfr130,Bfr110],[6,43657638,75765459,1022148,900000120,1509324,12470118,22423014,10557147,900000300,39301560,5667194,19219235,2967084,693108,906747606,2017956,9714060]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr81,Bfr137,Bfr138,Bfr69,Bfr13,Bfr139],[12,1800000600,1386216,497680216,77456756,127932936,125888640,1800000240,3018648,24940236,29024872,148745388,165918396,192335100,(-106481628),51732813,5934168,4035912]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr19,Bfr3,Bfr88,Bfr4,Bfr5,Bfr68,Bfr80,Bfr81,Bfr138,Bfr148,Bfr149,Bfr163,Bfr164,Bfr161],[2,300000100,989028,231036,78109224,21322156,20981440,300000040,503108,14512436,24790898,27653066,(-17746938),608173,672652,4156706,17746938,32055850]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr5,Bfr29,Bfr80,Bfr138,Bfr148,Bfr149,Bfr165,Bfr163,Bfr164,Bfr162],[2,300000100,989028,231036,27653066,35291254,340716,300000040,503108,33469602,3809458,(-7256218),3230853,672652,18957166,4156706,7256218,20397750]⟩,⟨[Bfr77,Bfr1,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr138,Bfr166,Bfr13,Bfr105,Bfr167],[12,1800000600,165918396,64883724,24025660,38989736,50998896,48954600,1800000240,3018648,24940236,29024872,71811348,(-68014608),13265793,5934168,1386216,4035912]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr81,Bfr138,Bfr168,Bfr14,Bfr169,Bfr170],[24,3600001200,11868336,322187582,251081062,159698322,155609730,3600000480,6037296,49880472,58049744,489825876,43334142,(-309130806),55381851,2772432,8071824,288502650]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr68,Bfr29,Bfr80,Bfr138,Bfr168,Bfr14,Bfr169,Bfr163,Bfr164],[4,600000200,1978056,55306132,21627908,16999632,16318200,600000080,1006216,27358468,1666404,23937116,(-22671536),4421931,462072,1345304,8313412,22671536]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr22,Bfr23,Bfr81,Bfr174,Bfr138,Bfr175,Bfr176,Bfr177,Bfr13,Bfr25,Bfr26],[108,16200005400,12475944,1272514088,499924002,18398664,16200002160,14697714,219656788,826656280,528856500,1443961016,190261360,1350456844,(-255000171),53407512,36323208,12470118]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr3,Bfr4,Bfr6,Bfr28,Bfr23,Bfr138,Bfr175,Bfr176,Bfr177,Bfr13,Bfr25,Bfr183,Bfr184,Bfr185,Bfr186],[28,4200001400,3234504,4770024,4200000560,41401346,16792538,56529676,117632236,68275100,385106164,(-61377743),13846392,9417128,138944352,3521756,665031628,755380512]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr2,Bfr3,Bfr4,Bfr28,Bfr81,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr190,Bfr184,Bfr188,Bfr191],[4,600000200,462072,100998932,681432,600000080,14512436,66939204,34881282,91168520,(-12433069),1978056,1345304,6199024,26185382,869590,37818454,732964]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr2,Bfr3,Bfr4,Bfr28,Bfr80,Bfr138,Bfr177,Bfr13,Bfr25,Bfr32,Bfr203,Bfr204,Bfr205,Bfr51,Bfr206],[12,1800000600,1386216,296893604,2044296,1800000240,43537308,19371924,(-41794896),33171549,5934168,4035912,18597072,17380708,26701656,1509324,275086456,237905184]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr18,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr211,Bfr212],[12,1800000600,1386216,252807632,9477576,2044296,1800000240,43537308,210295188,119550368,316856208,219728812,(-41397987),5934168,4035912,18597072,56888136,3018648]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr22,Bfr23,Bfr81,Bfr174,Bfr138,Bfr175,Bfr176,Bfr103,Bfr70,Bfr26],[108,16200005400,53407512,12475944,1272514088,499924002,18398664,16200002160,14697714,219656788,826656280,528856500,1443961016,190261360,1350456844,255000171,36323208,12470118]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr19,Bfr3,Bfr4,Bfr28,Bfr138,Bfr175,Bfr176,Bfr103,Bfr70,Bfr32,Bfr190,Bfr184],[12,1800000600,5934168,1386216,143504804,69054188,116389300,2044296,1800000240,43537308,37506832,79301728,139231532,26304747,4035912,18597072,22413592,1509324]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr175,Bfr213,Bfr176,Bfr103,Bfr70,Bfr32,Bfr203,Bfr205],[12,1800000600,5934168,1386216,150101006,2044296,1800000240,43537308,61330990,5031080,50486152,23784496,139231532,26304747,4035912,18597072,32271506,1509324]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr103,Bfr70,Bfr32,Bfr211,Bfr212],[12,1800000600,5934168,1386216,252807632,9477576,2044296,1800000240,43537308,210295188,119550368,316856208,219728812,41397987,4035912,18597072,56888136,3018648]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr22,Bfr23,Bfr81,Bfr174,Bfr138,Bfr175,Bfr176,Bfr72,Bfr214,Bfr26],[108,16200005400,53407512,12475944,1272514088,499924002,18398664,16200002160,14697714,219656788,826656280,528856500,1443961016,190261360,1350456844,36323208,255000171,12470118]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr2,Bfr19,Bfr3,Bfr4,Bfr28,Bfr138,Bfr175,Bfr176,Bfr72,Bfr214,Bfr32,Bfr190,Bfr184],[12,1800000600,5934168,1386216,143504804,69054188,116389300,2044296,1800000240,43537308,37506832,79301728,139231532,4035912,26304747,18597072,22413592,1509324]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr175,Bfr176,Bfr72,Bfr214,Bfr32,Bfr203,Bfr205],[12,1800000600,5934168,1386216,173885502,2044296,1800000240,43537308,132684478,52600072,142706976,26701656,139231532,4035912,26304747,18597072,8487010,1509324]⟩,⟨[Bfr77,Bfr1,Bfr16,Bfr17,Bfr18,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr72,Bfr214,Bfr32,Bfr211,Bfr212],[12,1800000600,5934168,1386216,252807632,9477576,2044296,1800000240,43537308,210295188,119550368,316856208,219728812,4035912,41397987,18597072,56888136,3018648]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr7,Bfr23,Bfr174,Bfr138,Bfr175,Bfr215,Bfr216,Bfr167],[14,6923196,1617252,209969936,100570560,28545195,26160183,2100000280,3521756,29096942,61845430,54477494,16398474,(-5282072),18792247,(-2101237894),(-2100000700),4708564]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr7,Bfr23,Bfr174,Bfr138,Bfr175,Bfr217,Bfr218,Bfr167],[42,20769588,4851756,629909808,301711680,85635585,78480549,6300000840,10565268,87290826,185536290,163432482,49195422,(-15846216),56376741,(-4203712982),2100000700,14125692]⟩,⟨[Bfr77,Bfr16,Bfr17,Bfr18,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr7,Bfr23,Bfr174,Bfr138,Bfr175,Bfr219,Bfr220,Bfr167],[14,6923196,1617252,209969936,100570560,28545195,26160183,2100000280,3521756,29096942,61845430,54477494,16398474,(-5282072),18792247,1237194,2100000700,4708564]⟩]
private theorem Bfrk10:FQ.allOk 17 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr20,Bfr78,Bfr3,Bfr4,Bfr22,Bfr28,Bfr23,Bfr73,Bfr79,Bfr80,Bfr82,Bfr83,Bfr84,Bfr85],[4,2025460,385324,93148576,66147669,24199209,229588,80,684627,6285344,684627,16145719,1546580,98163122,106663,1340180,58967887,38615843]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr78,Bfr3,Bfr4,Bfr22,Bfr28,Bfr29,Bfr23,Bfr83,Bfr87,Bfr176,Bfr225],[2,773290,1012730,192662,14370438,29517472,28520854,18892508,114794,40,502308,4422628,4392986,502308,670090,12735934,10659616,106663]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr20,Bfr3,Bfr4,Bfr6,Bfr22,Bfr7,Bfr29,Bfr23,Bfr73,Bfr82,Bfr83,Bfr84,Bfr215,Bfr216],[4,2025460,385324,54532733,27531826,229588,80,6285344,684627,50244364,38615843,684627,40344928,106663,1340180,20352044,(-20931436),(-1546580)]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr20,Bfr3,Bfr4,Bfr6,Bfr22,Bfr7,Bfr29,Bfr23,Bfr73,Bfr82,Bfr83,Bfr84,Bfr217,Bfr218],[12,6076380,1155972,163598199,82595478,688764,240,18856032,2053881,150733092,115847529,2053881,121034784,319989,4020540,61056132,(-61247728),1546580]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr78,Bfr3,Bfr4,Bfr6,Bfr22,Bfr29,Bfr23,Bfr82,Bfr83,Bfr84,Bfr219,Bfr220],[4,2025460,385324,54532733,9899436,37431262,40344928,229588,80,6285344,684627,28716407,684627,106663,1340180,20352044,19384856,1546580]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr79,Bfr80,Bfr89,Bfr83,Bfr90],[6,3038190,577986,82826040,33527400,11636218,19515020,24629256,24284874,120,1506924,13267884,14745166,2319870,38861394,666915,2010270,34260186]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr23,Bfr79,Bfr80,Bfr24,Bfr72,Bfr90],[6,3038190,577986,82826040,33527400,2790962,28360276,24629256,24284874,120,1506924,13267884,5899910,2319870,38861394,6697725,2010270,34260186]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr3,Bfr4,Bfr22,Bfr28,Bfr29,Bfr23,Bfr79,Bfr99,Bfr100,Bfr101,Bfr102,Bfr25],[1,506365,96331,12128382,24204990,14260427,57397,20,251154,2211314,2196493,251154,386645,4943163,1424804,9446254,1409760,335045]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr20,Bfr3,Bfr4,Bfr22,Bfr28,Bfr29,Bfr23,Bfr79,Bfr99,Bfr100,Bfr101,Bfr103,Bfr72],[1,506365,96331,12128382,24204990,14260427,57397,20,251154,2211314,2196493,251154,386645,4943163,1424804,9446254,1409760,335045]⟩,⟨[Bfr223,Bfr1,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr7,Bfr29,Bfr93,Bfr104,Bfr13,Bfr105,Bfr109,Bfr107,Bfr110],[6,2319870,82826040,10687276,11233806,10889424,120,1506924,13267884,4553698,48789196,82221772,1975388,3038190,577986,28550155,2010270,28550155]⟩,⟨[Bfr223,Bfr1,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr7,Bfr29,Bfr93,Bfr104,Bfr114,Bfr112,Bfr14,Bfr113,Bfr110],[6,2319870,82826040,10687276,11233806,10889424,120,1506924,13267884,4553698,48789196,82221772,1975388,28550155,3038190,577986,2010270,28550155]⟩,⟨[Bfr223,Bfr1,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr7,Bfr29,Bfr93,Bfr104,Bfr118,Bfr112,Bfr116,Bfr117,Bfr110],[6,2319870,82826040,10687276,11233806,10889424,120,1506924,13267884,4553698,48789196,82221772,1975388,28550155,3038190,577986,2010270,28550155]⟩,⟨[Bfr223,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr28,Bfr29,Bfr8,Bfr92,Bfr104,Bfr126,Bfr127,Bfr128,Bfr129,Bfr130,Bfr110],[3,33992485,16826272,5616903,5444712,60,753462,6633942,1429330,7420535,1159935,987694,11482634,1519095,288993,4464483,1005135,4823493]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr19,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr80,Bfr234,Bfr137,Bfr138,Bfr69,Bfr13,Bfr139],[16,6186320,1541296,149948092,39876198,142761048,320,4018464,11680345,23700679,23519990,103605748,70921348,15404210,(-94441338),20941442,8101840,5360720]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr68,Bfr80,Bfr138,Bfr148,Bfr149,Bfr51,Bfr163,Bfr164],[2,773290,1012730,192662,27608680,11175800,8209752,8094958,40,502308,14745166,12180508,(-11420062),2232575,670090,1036316,4422628,11420062]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr2,Bfr3,Bfr4,Bfr6,Bfr22,Bfr81,Bfr138,Bfr176,Bfr148,Bfr149,Bfr232,Bfr235,Bfr151,Bfr160],[1,386645,506365,96331,21651852,57397,20,2211314,251154,11707289,9446254,24222316,(-1409760),335045,5000785,9195100,7372583,25260475]⟩,⟨[Bfr222,Bfr1,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr80,Bfr234,Bfr138,Bfr166,Bfr13,Bfr105,Bfr167],[2,773290,19513722,3080842,2288788,16304710,40,502308,2037701,2384927,3325104,12180508,8094958,(-11420062),2232575,1012730,192662,670090]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr36,Bfr2,Bfr3,Bfr88,Bfr4,Bfr5,Bfr68,Bfr80,Bfr138,Bfr168,Bfr14,Bfr169,Bfr51,Bfr163,Bfr164],[2,773290,1012730,27608680,11175800,8209752,8094958,40,502308,14745166,12180508,(-11420062),2232575,192662,670090,1036316,4422628,11420062]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr138,Bfr176,Bfr168,Bfr14,Bfr169,Bfr232,Bfr235,Bfr151,Bfr253],[1,386645,506365,13804340,17730337,57397,20,251154,2211314,6432406,18194620,(-907452),96331,335045,16708074,6432406,7372583,20237395]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr20,Bfr3,Bfr4,Bfr22,Bfr29,Bfr23,Bfr174,Bfr138,Bfr175,Bfr176,Bfr177,Bfr13,Bfr25,Bfr26],[81,31318245,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,1022514234,(-193797864),41015565,27138645,9950913]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr3,Bfr4,Bfr28,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr190,Bfr184,Bfr259,Bfr51,Bfr229],[2,773290,192662,17886594,114794,40,7372583,12711256,36082128,(-4326444),1012730,670090,2949955,10199716,251154,19921802,33416148,24912206]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr3,Bfr4,Bfr28,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr183,Bfr184,Bfr51,Bfr206,Bfr260],[164,63409780,15798284,2084078744,9413108,3280,604551806,739426568,2352941648,(-92429251),83043860,54947380,241896310,89916508,64951006,2650207628,2823611748,88712756]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr2,Bfr86,Bfr3,Bfr4,Bfr28,Bfr138,Bfr176,Bfr13,Bfr25,Bfr32,Bfr183,Bfr51,Bfr206,Bfr261],[6,2319870,577986,30914924,54470906,35095528,344382,120,22117749,(-9139970),13698908,3038190,2010270,8849865,25955558,74292886,21778848,1506924]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr6,Bfr138,Bfr175,Bfr176,Bfr177,Bfr13,Bfr25,Bfr184,Bfr232,Bfr235,Bfr151],[3,1159935,288993,41413020,12107834,172191,60,6633942,9105983,25260475,34201390,(-6489666),1519095,1005135,376731,(-50917678),5338673,22117749]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr28,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr205,Bfr51,Bfr206,Bfr260],[80,30931600,7706480,1694153840,1388936628,4591760,1600,294903320,(-147451660),131481320,166640705,40509200,26803600,117998200,14745166,1631549240,1546754100,9398012]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr2,Bfr86,Bfr3,Bfr4,Bfr28,Bfr80,Bfr138,Bfr177,Bfr13,Bfr25,Bfr32,Bfr51,Bfr206,Bfr261],[8,3093160,770648,110434720,141842696,29490332,459176,160,29490332,16342200,(-29490332),12977779,4050920,2680360,11799820,133664592,80949580,2009232]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr36,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr211,Bfr212],[6,2319870,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,108587420,(-20513952),3038190,2010270,8849865,29166258,1506924]⟩,⟨[Bfr222,Bfr1,Bfr17,Bfr19,Bfr20,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr211,Bfr212],[6,2319870,577986,4822710,38518052,344382,120,22117749,66553102,59935924,158176134,108587420,(-20513952),3038190,2010270,8849865,29166258,1506924]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr20,Bfr3,Bfr4,Bfr22,Bfr29,Bfr23,Bfr174,Bfr138,Bfr175,Bfr176,Bfr103,Bfr70,Bfr26],[81,31318245,41015565,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,1022514234,193797864,27138645,9950913]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr19,Bfr86,Bfr3,Bfr4,Bfr28,Bfr138,Bfr175,Bfr176,Bfr103,Bfr70,Bfr32,Bfr183,Bfr184],[6,2319870,3038190,577986,34394704,29188352,13538322,344382,120,22117749,18211966,26305282,68402780,12979332,2010270,8849865,24215668,753462]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr28,Bfr29,Bfr138,Bfr175,Bfr213,Bfr176,Bfr103,Bfr70,Bfr32,Bfr205],[6,2319870,3038190,577986,87217934,13538322,344382,120,18399529,7436440,(-7534620),26970311,12873293,68402780,12979332,2010270,5131645,753462]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr103,Bfr70,Bfr32,Bfr211,Bfr212],[6,2319870,3038190,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,108587420,20513952,2010270,8849865,29166258,1506924]⟩]
private theorem Bfrk11:FQ.allOk 17 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr20,Bfr3,Bfr4,Bfr22,Bfr29,Bfr23,Bfr174,Bfr138,Bfr175,Bfr176,Bfr72,Bfr214,Bfr26],[81,31318245,41015565,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,1022514234,27138645,193797864,9950913]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr19,Bfr86,Bfr3,Bfr4,Bfr28,Bfr138,Bfr175,Bfr176,Bfr72,Bfr214,Bfr32,Bfr183,Bfr184],[6,2319870,3038190,577986,34394704,29188352,13538322,344382,120,22117749,18211966,26305282,68402780,2010270,12979332,8849865,24215668,753462]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr28,Bfr29,Bfr138,Bfr175,Bfr213,Bfr176,Bfr72,Bfr214,Bfr32,Bfr205],[6,2319870,3038190,577986,87217934,13538322,344382,120,18399529,7436440,(-7534620),26970311,12873293,68402780,2010270,12979332,5131645,753462]⟩,⟨[Bfr222,Bfr1,Bfr16,Bfr17,Bfr36,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr176,Bfr72,Bfr214,Bfr32,Bfr211,Bfr212],[6,2319870,3038190,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,108587420,2010270,20513952,8849865,29166258,1506924]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr234,Bfr138,Bfr215,Bfr216,Bfr167,Bfr262],[2,1012730,192662,19513722,3080842,2288788,16304710,40,502308,2037701,2384927,3325104,8094958,(-11420062),(-12953798),(-773290),670090,2232575]⟩,⟨[Bfr222,Bfr17,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr234,Bfr138,Bfr215,Bfr216,Bfr167,Bfr263,Bfr13],[2,192662,19513722,3080842,2288788,16304710,40,502308,2037701,2384927,3325104,8094958,(-11420062),(-12953798),(-773290),670090,2232575,1012730]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr20,Bfr3,Bfr4,Bfr22,Bfr29,Bfr23,Bfr174,Bfr138,Bfr175,Bfr215,Bfr216,Bfr167,Bfr264,Bfr26],[81,41015565,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,991195989,(-31318245),27138645,193797864,9950913]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr19,Bfr86,Bfr3,Bfr4,Bfr28,Bfr138,Bfr175,Bfr215,Bfr216,Bfr167,Bfr264,Bfr32,Bfr183,Bfr184],[6,3038190,577986,34394704,29188352,13538322,344382,120,22117749,18211966,26305282,66082910,(-2319870),2010270,12979332,8849865,24215668,753462]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr28,Bfr174,Bfr138,Bfr215,Bfr216,Bfr167,Bfr264,Bfr32,Bfr205,Bfr51,Bfr268],[6,3038190,577986,82518928,13538322,344382,120,22117749,30445592,83802156,75480922,(-2319870),2010270,12979332,8849865,753462,115317684,14097018]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr19,Bfr3,Bfr4,Bfr28,Bfr81,Bfr174,Bfr138,Bfr215,Bfr216,Bfr167,Bfr264,Bfr32,Bfr211,Bfr212],[6,3038190,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,106267550,(-2319870),2010270,20513952,8849865,29166258,1506924]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr234,Bfr138,Bfr217,Bfr218,Bfr167,Bfr269],[6,3038190,577986,58541166,9242526,6866364,48914130,120,1506924,6113103,7154781,9975312,24284874,(-34260186),(-38088104),773290,2010270,6697725]⟩,⟨[Bfr222,Bfr36,Bfr2,Bfr19,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr234,Bfr138,Bfr217,Bfr218,Bfr167,Bfr270,Bfr13,Bfr105],[6,58541166,9242526,6866364,48914130,120,1506924,6113103,7154781,9975312,24284874,(-34260186),(-38088104),773290,2010270,6697725,3038190,577986]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr19,Bfr20,Bfr3,Bfr4,Bfr22,Bfr28,Bfr23,Bfr174,Bfr138,Bfr175,Bfr217,Bfr218,Bfr167,Bfr271],[3,1519095,288993,35384778,12370959,701566,172191,60,753462,6633942,2949955,5274780,13627847,14710915,21372708,386645,1005135,4229280]⟩,⟨[Bfr222,Bfr16,Bfr17,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr28,Bfr23,Bfr174,Bfr234,Bfr138,Bfr175,Bfr219,Bfr220,Bfr167],[42,21267330,4045902,465433898,245367618,154862610,840,10548468,53091267,39783921,76693548,38122414,76225968,(-38552274),80035422,5742268,16239090,14071890]⟩]
private theorem Bfrk12:FQ.allOk 17 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr77,Bfr1,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr104,Bfr13,Bfr105,Bfr106,Bfr107,Bfr108],[6,900000300,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,35905674,13265793,2967084,693108,8501826,2017956,8501826]⟩,⟨[Bfr77,Bfr1,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr104,Bfr111,Bfr112,Bfr14,Bfr113,Bfr108],[6,900000300,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,35905674,13265793,8501826,2967084,693108,2017956,8501826]⟩,⟨[Bfr77,Bfr1,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr104,Bfr115,Bfr112,Bfr116,Bfr117,Bfr108],[6,900000300,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,35905674,13265793,8501826,2967084,693108,2017956,8501826]⟩,⟨[Bfr77,Bfr18,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr79,Bfr104,Bfr13,Bfr105,Bfr123,Bfr124,Bfr125,Bfr108],[6,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,900000300,13265793,519126,693108,2447958,935905974,2017956,8501826]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr18,Bfr2,Bfr3,Bfr4,Bfr28,Bfr187,Bfr81,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr184,Bfr188,Bfr189],[4,600000200,462072,90082248,116391176,681432,600000080,14512436,41376304,66939204,46407384,114220724,(-8768249),1978056,1345304,6199024,503108,101715320,41376304]⟩,⟨[Bfr77,Bfr1,Bfr17,Bfr2,Bfr3,Bfr4,Bfr28,Bfr192,Bfr81,Bfr138,Bfr176,Bfr177,Bfr13,Bfr25,Bfr32,Bfr190,Bfr188,Bfr193,Bfr194],[4,600000200,462072,137521712,681432,600000080,14512436,8695900,66939204,8793582,38993120,(-3737169),1978056,1345304,6199024,17489482,29122554,8695900,1006216]⟩,⟨[Bfr222,Bfr1,Bfr36,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr104,Bfr13,Bfr105,Bfr106,Bfr107,Bfr108],[12,4639740,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,73083048,26790900,6076380,1155972,17130093,4020540,17130093]⟩,⟨[Bfr222,Bfr1,Bfr36,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr104,Bfr111,Bfr112,Bfr14,Bfr113,Bfr108],[12,4639740,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,73083048,26790900,17130093,6076380,1155972,4020540,17130093]⟩,⟨[Bfr222,Bfr1,Bfr36,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr80,Bfr104,Bfr115,Bfr112,Bfr116,Bfr117,Bfr108],[12,4639740,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,73083048,26790900,17130093,6076380,1155972,4020540,17130093]⟩,⟨[Bfr222,Bfr36,Bfr2,Bfr19,Bfr86,Bfr3,Bfr88,Bfr4,Bfr5,Bfr6,Bfr23,Bfr79,Bfr104,Bfr13,Bfr105,Bfr123,Bfr124,Bfr125,Bfr108],[12,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,4639740,26790900,1007907,1155972,5068473,77722788,4020540,17130093]⟩]
private theorem Bfrk13:FQ.allOk 18 Bfrc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointG256_2_63:Rules53 .g 256 ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk7 5 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d1x0
    ·rcases step53 k (71) with d2x0|d2x0
     ·rcases step53 p (999) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 23 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 24 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 1 h.q.he.1 h.q.hv.2 z0x0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (70) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz um ut rb ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz um ut rb ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases splitGap53 h.q.hp (by decide) (255) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor ut av uk cm hg lf z0x1 d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 un uk lf z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor ut uv av z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av uk lf z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av uk lf z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.pole.1 h.pay.floor uv av lf z0x1 d0x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk8 31 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 1 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 9 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 2 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 5 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d0x0 d1x0
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 3 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 0 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 1 h.q.ha lm high.eq g0x0 wax0 d0x1 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 20 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
       ·rcases step53 p (834) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 21 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut uv high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 5 h.q.he.2 h.q.ha lm g0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG25663
