import ProximityPrize.SubmissionLower.FastQ0
import ProximityPrize.SubmissionLower.FastQ1
import ProximityPrize.SubmissionLower.FastQ2
import ProximityPrize.SubmissionLower.FastQ3
import ProximityPrize.SubmissionLower.FastQ4
import ProximityPrize.SubmissionLower.FastQ5
import ProximityPrize.SubmissionLower.FastQ6
import ProximityPrize.SubmissionLower.FastQ7
import ProximityPrize.SubmissionLower.FastQ8
import ProximityPrize.SubmissionLower.FastQ9
import ProximityPrize.SubmissionLower.PeakAxis5x3
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog.Ridge
open Atlas71.Physical.Mixed.Numeric
theorem tail37000 : depthTail 37000 12145 = 13854749722921008 := by decide +kernel
theorem tally37000 : SecantCost.TallySums 37000 12145 7401 1300540383455340 2844618643389923928 9801716189798402838624 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem newDrift113 : drift 37000 12145 1930319433 259408 5 6001 1 7401 = 7866220390004090492400754503108 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally113 : SecantCost.tally 37000 12145 1930319433 259408 11000 1 7401 = 637732697361572067551074752936 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b113 : Wide.Book := ⟨PeakGrid.plan113,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7866220390004090492400754503108,13854749722921008,7785132389946347739168340,3024,159433174340393016887768688234⟩
theorem c113 : b113.Checked := ⟨valid37000_27107,PeakGrid.audit113,newDrift113,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 159433174340393016887768688234 ≤ 637732697361572067551074752936 by decide) newTally113.symm⟩
theorem newDrift114 : drift 37000 12145 1930319433 259408 5 6001 2 7401 = 7811489640509170498928882069640 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally114 : SecantCost.tally 37000 12145 1930319433 259408 11000 2 7401 = 632349493592850182827689524112 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b114 : Wide.Book := ⟨PeakGrid.plan114,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7811489640509170498928882069640,13854749722921008,7934057237675300358564208,3024,158087373398212545706922381028⟩
theorem c114 : b114.Checked := ⟨valid37000_27107,PeakGrid.audit114,newDrift114,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 158087373398212545706922381028 ≤ 632349493592850182827689524112 by decide) newTally114.symm⟩
theorem newDrift115 : drift 37000 12145 1930319433 274475 5 6001 3 7401 = 8216825545931722561024466576796 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally115 : SecantCost.tally 37000 12145 1930319433 274475 11000 3 7401 = 664319907608969702297387348028 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b115 : Wide.Book := ⟨PeakGrid.plan115,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,8216825545931722561024466576796,13854749722921008,8420416117933977269161768,3024,166079976902242425574346837007⟩
theorem c115 : b115.Checked := ⟨valid37000_27107,PeakGrid.audit115,newDrift115,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 166079976902242425574346837007 ≤ 664319907608969702297387348028 by decide) newTally115.symm⟩
theorem newDrift116 : drift 37000 12145 1930319433 274475 5 6001 4 7401 = 8162094796436802567552594143328 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally116 : SecantCost.tally 37000 12145 1930319433 274475 11000 4 7401 = 658936703840247817574002119204 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b116 : Wide.Book := ⟨PeakGrid.plan116,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,8162094796436802567552594143328,13854749722921008,8639749637305799187280544,3024,164734175960061954393500529801⟩
theorem c116 : b116.Checked := ⟨valid37000_27107,PeakGrid.audit116,newDrift116,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 164734175960061954393500529801 ≤ 658936703840247817574002119204 by decide) newTally116.symm⟩
theorem newDrift117 : drift 37000 12145 1930319433 269295 5 6001 5 7401 = 7949194187482633536592208604900 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally117 : SecantCost.tally 37000 12145 1930319433 269295 11000 5 7401 = 640711412056295397659791230780 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b117 : Wide.Book := ⟨PeakGrid.plan117,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7949194187482633536592208604900,13854749722921008,7970245807860129809822136,3024,160177853014073849414947807695⟩
theorem c117 : b117.Checked := ⟨valid37000_27107,PeakGrid.audit117,newDrift117,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 160177853014073849414947807695 ≤ 640711412056295397659791230780 by decide) newTally117.symm⟩
theorem newDrift118 : drift 37000 12145 1930319433 269295 5 6001 6 7401 = 7894463437987713543120336171432 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally118 : SecantCost.tally 37000 12145 1930319433 269295 11000 6 7401 = 635328208287573512936406001956 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b118 : Wide.Book := ⟨PeakGrid.plan118,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7894463437987713543120336171432,13854749722921008,8131588693107575739197556,3024,158832052071893378234101500489⟩
theorem c118 : b118.Checked := ⟨valid37000_27107,PeakGrid.audit118,newDrift118,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 158832052071893378234101500489 ≤ 635328208287573512936406001956 by decide) newTally118.symm⟩
theorem newDrift119 : drift 37000 12145 1930319433 264117 5 6001 7 7401 = 7681623898477351172019984807948 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally119 : SecantCost.tally 37000 12145 1930319433 264117 11000 7 7401 = 617107874838762108672847941972 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b119 : Wide.Book := ⟨PeakGrid.plan119,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7681623898477351172019984807948,13854749722921008,7496690627892277987436472,3024,154276968709690527168211985493⟩
theorem c119 : b119.Checked := ⟨valid37000_27107,PeakGrid.audit119,newDrift119,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 154276968709690527168211985493 ≤ 617107874838762108672847941972 by decide) newTally119.symm⟩
theorem newDrift120 : drift 37000 12145 1930319433 264117 5 6001 8 7401 = 7626893148982431178548112374480 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally120 : SecantCost.tally 37000 12145 1930319433 264117 11000 8 7401 = 611724671070040223949462713148 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b120 : Wide.Book := ⟨PeakGrid.plan120,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7626893148982431178548112374480,13854749722921008,7652424801150657743973720,3024,152931167767510055987365678287⟩
theorem c120 : b120.Checked := ⟨valid37000_27107,PeakGrid.audit120,newDrift120,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 152931167767510055987365678287 ≤ 611724671070040223949462713148 by decide) newTally120.symm⟩
theorem newDrift121 : drift 37000 12145 1930319433 275962 5 6001 9 7401 = 7933846180432454206128641046852 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally121 : SecantCost.tally 37000 12145 1930319433 275962 11000 9 7401 = 635707207173983530217453920224 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b121 : Wide.Book := ⟨PeakGrid.plan121,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7933846180432454206128641046852,13854749722921008,7384276829537000589867216,3024,158926801793495882554363480056⟩
theorem c121 : b121.Checked := ⟨valid37000_27107,PeakGrid.audit121,newDrift121,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 158926801793495882554363480056 ≤ 635707207173983530217453920224 by decide) newTally121.symm⟩
theorem newDrift122 : drift 37000 12145 1930319433 275962 5 6001 10 7401 = 7879115430937534212656768613384 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally122 : SecantCost.tally 37000 12145 1930319433 275962 11000 10 7401 = 630324003405261645494068691400 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b122 : Wide.Book := ⟨PeakGrid.plan122,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7879115430937534212656768613384,13854749722921008,7538596480406812322764880,3024,157581000851315411373517172850⟩
theorem c122 : b122.Checked := ⟨valid37000_27107,PeakGrid.audit122,newDrift122,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 157581000851315411373517172850 ≤ 630324003405261645494068691400 by decide) newTally122.symm⟩
theorem newDrift123 : drift 37000 12145 1930319433 262301 5 6001 11 7401 = 7407249845521224045221464224924 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally123 : SecantCost.tally 37000 12145 1930319433 262301 11000 11 7401 = 591072891455832358986538803156 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b123 : Wide.Book := ⟨PeakGrid.plan123,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7407249845521224045221464224924,13854749722921008,7470592530336102347562720,3024,147768222863958089746634700789⟩
theorem c123 : b123.Checked := ⟨valid37000_27107,PeakGrid.audit123,newDrift123,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 147768222863958089746634700789 ≤ 591072891455832358986538803156 by decide) newTally123.symm⟩
theorem newDrift124 : drift 37000 12145 1930319433 262301 5 6001 12 7401 = 7352519096026304051749591791456 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally124 : SecantCost.tally 37000 12145 1930319433 262301 11000 12 7401 = 585689687687110474263153574332 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b124 : Wide.Book := ⟨PeakGrid.plan124,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,7352519096026304051749591791456,13854749722921008,6488107935617483519527800,3024,146422421921777618565788393583⟩
theorem c124 : b124.Checked := ⟨valid37000_27107,PeakGrid.audit124,newDrift124,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 146422421921777618565788393583 ≤ 585689687687110474263153574332 by decide) newTally124.symm⟩
theorem newDrift125 : drift 37000 12145 1930319433 240442 5 6001 13 7401 = 6630329860446495118034204307540 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally125 : SecantCost.tally 37000 12145 1930319433 240442 11000 13 7401 = 526114359994658035729679910528 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b125 : Wide.Book := ⟨PeakGrid.plan125,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,6630329860446495118034204307540,13854749722921008,5907791911393259524343060,3024,131528589998664508932419977632⟩
theorem c125 : b125.Checked := ⟨valid37000_27107,PeakGrid.audit125,newDrift125,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 131528589998664508932419977632 ≤ 526114359994658035729679910528 by decide) newTally125.symm⟩
theorem newDrift126 : drift 37000 12145 1930319433 240442 5 6001 14 7401 = 6575599110951575124562331874072 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally126 : SecantCost.tally 37000 12145 1930319433 240442 11000 14 7401 = 520731156225936151006294681704 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b126 : Wide.Book := ⟨PeakGrid.plan126,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,6575599110951575124562331874072,13854749722921008,6057277810246455298915392,3024,130182789056484037751573670426⟩
theorem c126 : b126.Checked := ⟨valid37000_27107,PeakGrid.audit126,newDrift126,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 130182789056484037751573670426 ≤ 520731156225936151006294681704 by decide) newTally126.symm⟩
theorem newDrift127 : drift 37000 12145 1930319433 240442 5 6001 15 7401 = 6520868361456655131090459440604 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally127 : SecantCost.tally 37000 12145 1930319433 240442 11000 15 7401 = 515347952457214266282909452880 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b127 : Wide.Book := ⟨PeakGrid.plan127,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,6520868361456655131090459440604,13854749722921008,6216905188577401333938310,3024,128836988114303566570727363220⟩
theorem c127 : b127.Checked := ⟨valid37000_27107,PeakGrid.audit127,newDrift127,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 128836988114303566570727363220 ≤ 515347952457214266282909452880 by decide) newTally127.symm⟩
theorem newDrift128 : drift 37000 12145 1930319433 240442 5 6001 16 7401 = 6466137611961735137618587007136 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally128 : SecantCost.tally 37000 12145 1930319433 240442 11000 16 7401 = 509964748688492381559524224056 := tally37000.calcTally (by decide) (by decide) (by decide +kernel)
def b128 : Wide.Book := ⟨PeakGrid.plan128,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,6466137611961735137618587007136,13854749722921008,6373050202943255046446912,3024,127491187172123095389881056014⟩
theorem c128 : b128.Checked := ⟨valid37000_27107,PeakGrid.audit128,newDrift128,tail37000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 127491187172123095389881056014 ≤ 509964748688492381559524224056 by decide) newTally128.symm⟩
theorem newDrift129 : drift 37000 12145 1930319433 127115 5 6001 17 7401 = 2950998433328144165100242634324 := part850_37000_7401.calcDrift (by decide) (by decide) (by decide +kernel)
def b129 : Uniform.Book := ⟨PeakGrid.plan129,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2950998433328144165100242634324,13854749722921008,2245805904239432752253880⟩
theorem c129 : b129.Checked := ⟨valid37000_27107,PeakGrid.audit129,newDrift129,tail37000,by decide +kernel⟩
theorem newDrift130 : drift 37000 12145 1930319433 134513 5 6001 21 6406 = 2958205148971927576367551669968 := part850_37000_6405.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b130 : Uniform.Book := ⟨PeakGrid.plan130,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2958205148971927576367551669968,13854749722921008,2352672357575556415285120⟩
theorem c130 : b130.Checked := ⟨valid37000_27107,PeakGrid.audit130,newDrift130,tail37000,by decide +kernel⟩
theorem newDrift131 : drift 37000 12145 1930319433 134513 5 6001 25 5381 = 2745862321665395778283706729616 := part850_37000_5380.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b131 : Uniform.Book := ⟨PeakGrid.plan131,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2745862321665395778283706729616,13854749722921008,2920435470367265413185040⟩
theorem c131 : b131.Checked := ⟨valid37000_27107,PeakGrid.audit131,newDrift131,tail37000,by decide +kernel⟩
theorem newDrift132 : drift 37000 12145 1930319433 130141 5 6001 33 3944 = 2249905330129009563596673620082 := peak850_37000_3943.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b132 : Uniform.Book := ⟨PeakGrid.plan132,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2249905330129009563596673620082,13854749722921008,3967296650837617065760000⟩
theorem c132 : b132.Checked := ⟨valid37000_27107,PeakGrid.audit132,newDrift132,tail37000,by decide +kernel⟩
theorem newDrift133 : drift 37000 12145 1930319433 132832 5 6001 41 3240 = 2027753601426577757146773863340 := peak850_37000_3239.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b133 : Uniform.Book := ⟨PeakGrid.plan133,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2027753601426577757146773863340,13854749722921008,4398027468213674489856000⟩
theorem c133 : b133.Checked := ⟨valid37000_27107,PeakGrid.audit133,newDrift133,tail37000,by decide +kernel⟩
theorem newDrift134 : drift 37000 12145 1930319433 152588 5 6001 49 3115 = 2268135171773575604993230906068 := peak850_37000_3114.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b134 : Uniform.Book := ⟨PeakGrid.plan134,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2268135171773575604993230906068,13854749722921008,5295804522948798080640000⟩
theorem c134 : b134.Checked := ⟨valid37000_27107,PeakGrid.audit134,newDrift134,tail37000,by decide +kernel⟩
theorem newDrift135 : drift 37000 12145 1930319433 158188 5 6001 57 2776 = 2170213583579116331816215170828 := peak850_37000_2775.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b135 : Uniform.Book := ⟨PeakGrid.plan135,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2170213583579116331816215170828,13854749722921008,6145040758230351640832000⟩
theorem c135 : b135.Checked := ⟨valid37000_27107,PeakGrid.audit135,newDrift135,tail37000,by decide +kernel⟩
theorem newDrift136 : drift 37000 12145 1930319433 166965 5 6001 65 2569 = 2166007282346113064170758512820 := peak850_37000_2568.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b136 : Uniform.Book := ⟨PeakGrid.plan136,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2166007282346113064170758512820,13854749722921008,7390731578344651752256000⟩
theorem c136 : b136.Checked := ⟨valid37000_27107,PeakGrid.audit136,newDrift136,tail37000,by decide +kernel⟩
theorem newDrift137 : drift 37000 12145 1930319433 186087 5 6001 73 2550 = 2400557773253023379848157142408 := part850_37000_2549.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b137 : Uniform.Book := ⟨PeakGrid.plan137,x37000_27107,2025,1930319433,6001,11000,1008,827,0,919,2400557773253023379848157142408,13854749722921008,7555746140802233351241600⟩
theorem c137 : b137.Checked := ⟨valid37000_27107,PeakGrid.audit137,newDrift137,tail37000,by decide +kernel⟩
theorem newDrift138 : drift 37000 12145 1930319433 187335 5 6001 81 2313 = 2247025998225224640717206600004 := peak850_37000_2312.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b138 : Uniform.Book := ⟨PeakGrid.plan138,x37000_27107,2025,1930319433,6001,11000,1008,827,0,980,2247025998225224640717206600004,13854749722921008,8086665171202986739328000⟩
theorem c138 : b138.Checked := ⟨valid37000_27107,PeakGrid.audit138,newDrift138,tail37000,by decide +kernel⟩
theorem newDrift139 : drift 37000 12145 1930319433 207235 5 6001 91 2278 = 2456631235615566632036168659968 := part850_37000_2277.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b139 : Uniform.Book := ⟨PeakGrid.plan139,x37000_27107,2025,1930319433,6001,11000,1008,827,0,980,2456631235615566632036168659968,13854749722921008,8409610632538127198681600⟩
theorem c139 : b139.Checked := ⟨valid37000_27107,PeakGrid.audit139,newDrift139,tail37000,by decide +kernel⟩
theorem col3_0 : PeakColumn7116 1008 1165 827 0 919 980 6001 11000 :=
  ⟨(Wide.Catalog.Row.extend 8 (Wide.Catalog.Row.extend 4 (Wide.Catalog.Row.extend 2 (Wide.Catalog.Row.extend 1 (Wide.Catalog.Row.single c113) (Wide.Catalog.Row.single c114)) (Wide.Catalog.Row.extend 3 (Wide.Catalog.Row.single c115) (Wide.Catalog.Row.single c116))) (Wide.Catalog.Row.extend 6 (Wide.Catalog.Row.extend 5 (Wide.Catalog.Row.single c117) (Wide.Catalog.Row.single c118)) (Wide.Catalog.Row.extend 7 (Wide.Catalog.Row.single c119) (Wide.Catalog.Row.single c120)))) (Wide.Catalog.Row.extend 12 (Wide.Catalog.Row.extend 10 (Wide.Catalog.Row.extend 9 (Wide.Catalog.Row.single c121) (Wide.Catalog.Row.single c122)) (Wide.Catalog.Row.extend 11 (Wide.Catalog.Row.single c123) (Wide.Catalog.Row.single c124))) (Wide.Catalog.Row.extend 14 (Wide.Catalog.Row.extend 13 (Wide.Catalog.Row.single c125) (Wide.Catalog.Row.single c126)) (Wide.Catalog.Row.extend 15 (Wide.Catalog.Row.single c127) (Wide.Catalog.Row.single c128))))),
   (Uniform.Catalog.Row.extend 40 (Uniform.Catalog.Row.extend 24 (Uniform.Catalog.Row.extend 20 (Uniform.Catalog.Row.single c129) (Uniform.Catalog.Row.single c130)) (Uniform.Catalog.Row.extend 32 (Uniform.Catalog.Row.single c131) (Uniform.Catalog.Row.single c132))) (Uniform.Catalog.Row.extend 56 (Uniform.Catalog.Row.extend 48 (Uniform.Catalog.Row.single c133) (Uniform.Catalog.Row.single c134)) (Uniform.Catalog.Row.extend 64 (Uniform.Catalog.Row.single c135) (Uniform.Catalog.Row.extend 72 (Uniform.Catalog.Row.single c136) (Uniform.Catalog.Row.single c137))))),
   (Uniform.Catalog.Row.extend 90 (Uniform.Catalog.Row.single c138) (Uniform.Catalog.Row.single c139))⟩
end Iris71.Geo.Radial.Quintic.Catalog.Ridge
end
