import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_joint_01
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.AP73
open FQ
noncomputable section
def wFv:R:=.le vw2 (.k 724)
def wFx:R:=.le vw2 (.k 725)
def wG1:R:=.eq (.mul 4 (.add (.sub vw3 vw4) vw6)) (.mul 5 (.k 1024))
def wG2:R:=.le (.k 1024) vw7
def wG3:R:=.le (.mul 2 (.add (.k 358) kw1)) (.sub vw4 vw5)
def wG4:R:=.le vw4 (.k 718)
def wG7:R:=.le (.mul 4 (.add (.k 344) kw1)) (.sub vw1 (.mul 2 vw0))
def wG8:R:=.le vw1 (.k 1379)
def wGB:R:=.le vw7 (.k 1328)
def wGC:R:=.le vw8 (.k 1364)
def wGH:R:=.le (.mul 2 (.add (.k 341) kw1)) (.sub vw3 vw4)
def wGI:R:=.le (.mul 2 (.add (.k 341) kw1)) (.sub vw2 vw3)
def wGJ:R:=.le vw2 (.k 684)
def wGK:R:=.eq (.mul 4 (.add (.sub vw0 vw1) vw2)) (.mul 6 (.k 1024))
def wGL:R:=.le (.add (.k 853) kw1) vw0
def wGM:R:=.le vw1 (.k 684)
def wGP:R:=.le vw4 (.k (-10246))
def wGQ:R:=.le vw5 (.k 40909)
def wGR:R:=.le (.add (.k (-10246)) kw1) vw5
def wGS:R:=.le vw6 (.k (-10246))
def wGT:R:=.le vw7 (.k 40913)
def wGU:R:=.le vw6 (.k (-10247))
def wGV:R:=.le vw7 (.k 40920)
def wGY:R:=.le (.add (.k (-10248)) kw1) vw5
def wGa:R:=.le (.add (.k (-10247)) kw1) vw5
def wGm:R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub vw1 vw2) vw4))
def wGp:R:=.le vw2 (.k 276)
def wGz:R:=.le (.sub vw2 vw3) (.mul 2 (.k 255))
def wH1:R:=.eq (.mul 4 (.add (.sub vw3 vw4) vw6)) (.mul 16 (.k 256))
def wH2:R:=.eq vw7 (.mul 3 (.k 256))
def wH3:R:=.le (.add (.k 1024) kw1) vw6
def wH4:R:=.eq (.mul 4 (.add (.sub vw3 vw4) vw5)) (.mul 16 (.k 256))
def wH5:R:=.eq vw6 (.mul 3 (.k 256))
def wH6:R:=.eq vw5 (.mul 3 (.k 256))
def wHU:R:=.eq (.mul 4 (.add (.sub vw2 vw3) vw10)) (.mul 6 (.k 256))
def wHV:R:=.eq vw10 (.sub (.add (.mul 2 vw8) vw9) vw3)
def wHW:R:=.eq vw8 (.k 256)
def wHX:R:=.ge (.mul 2 (.sub (.mul 3 vw3) (.mul 2 vw8))) (.add (.mul 3 (.sub vw9 vw0)) vw5)
def wHY:R:=.le (.mul 5 vw10) (.add (.add (.sub (.add (.mul 4 vw8) (.mul 4 vw3)) (.mul 2 vw5)) (.mul 5 vw0)) kw2)
def wHZ:R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 vw2) (.mul 4 vw10)) vw9) vw5)) (.mul 4 vw7)) (.mul 10 vw4)) (.mul 48 vw0)) (.k 28)) vw6
def wHa:R:=.le vw6 (.k 304)
def wHb:R:=.le vw7 (.k 340)
def wHk:R:=.eq (.mul 4 (.add (.sub vw2 vw3) vw8)) (.mul 6 (.k 256))
def wHl:R:=.eq vw8 (.sub (.add (.mul 2 vw5) vw6) vw3)
def wHm:R:=.eq (.mul 4 (.add (.sub vw0 vw1) vw3)) (.mul 6 (.k 256))
def wHn:R:=.eq vw3 (.sub (.add (.mul 2 vw2) vw4) vw1)
def wHo:R:=.le (.k 256) vw2
def wHp:R:=.eq vw6 (.sub (.add (.mul 2 vw4) vw5) vw2)
def wHq:R:=.le kw0 (.sub (.add (.sub (.mul 2 vw2) vw6) vw3) vw5)
def wHr:R:=.eq vw7 (.sub (.add (.mul 2 vw6) vw8) vw3)
def wHs:R:=.le kw0 (.sub (.add (.sub (.mul 2 vw3) vw7) vw4) vw8)
def wHt:R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 vw2) (.mul 4 vw7)) vw8) vw4)) (.mul 15 vw4)) (.mul 42 vw0)) (.k 31)) (.mul 15 vw8)) (.mul 20 (.sub (.add (.add (.sub (.mul 2 vw3) vw7) kw1) vw4) vw8))) (.mul 2 vw5)
def wHu:R:=.le (.sub vw3 vw4) (.mul 2 (.k 85))
def wIN:R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub vw2 vw3) vw6))
def wIO:R:=.le vw7 (.k 176)
def wIP:R:=.le vw8 (.k 213)
def wIY:R:=.le vw2 (.k 68)
def wJo:R:=.le (.mul 4 (.add (.k 512) kw1)) (.sub vw1 (.mul 2 vw0))
def wJp:R:=.le vw1 (.k 2049)
def wKe:R:=.le vw7 kw10
def wKi:R:=.le (.add (.k 54) kw1) vw2
def wKj:R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 vw2) (.mul 4 vw5)) vw6) vw4)) (.mul 15 vw4)) (.mul 42 vw0)) (.k 21)) (.mul 15 vw6)) (.mul 20 (.sub (.add (.mul 3 vw4) vw1) (.mul 2 vw0)))) (.mul 2 vw7)
def wKk:R:=.le (.sub vw3 vw4) (.mul 2 (.k 25))
def wKl:R:=.le vw7 (.k 74)
def wKm:R:=.le vw6 (.k 54)
def wKn:R:=.le vw1 (.k 55)
def wL7:R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub vw2 vw3) vw5))
def wL8:R:=.le (.sub vw3 vw4) (.mul 2 kw10)
def wL9:R:=.le vw6 (.k 213)
def wNl:R:=.lt (.add (.mul 0 (.add vw0 vw1)) (.mul 500000 vw2)) kw0
def wNm:R:=.le vw3 vw2
def wNp:R:=.le (.mul 2 vw3) (.mul 4 (.add (.sub vw0 vw1) vw2))
def wNq:R:=.le (.mul 4 (.add (.sub vw0 vw1) vw2)) vw3
def C4:Int:=2000
def D2:Int:=3000
def F0:Int:=1000
def JB:Int:=1397798886
def Ln:Int:=90019406
def On:Int:=88600824
def Q0:Int:=55311776
def Sz:Int:=-915537291
def W0:Int:=157255764
end
end ProximityPrize.SubmissionBinaryLower.AP73
