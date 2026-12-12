import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
def lowExtension6416 : Plan := ⟨5420001,5420100,20972,1375,485,339,4106451102,8272194⟩
theorem lowExtension6416_q1 : Ticket lowExtension6416 1 499990000000000000 ⟨374321636011764,379388393730,126462797910,0⟩ ⟨374692079745684,41985082530,13995027510,0⟩ := by decide +kernel
theorem lowExtension6416_q2 : Ticket lowExtension6416 2 999980000000000000 ⟨748643226765096,758776743360,252925581120,0⟩ ⟨749384114232936,83970120960,27990040320,0⟩ := by decide +kernel
theorem lowExtension6416_deg : lowExtension6416.degree≤6118 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
