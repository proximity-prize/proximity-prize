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
import ProximityPrize.SubmissionLower.PeakAxis5x1
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog.Ridge
open Atlas71.Physical.Mixed.Numeric
theorem tail75000 : depthTail 75000 24618 = 233863991549338920 := by decide +kernel
theorem tally75000 : SecantCost.TallySums 75000 24618 15001 21948768668262840 97319577463571604912 679734014548599902325792 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem newDrift46 : drift 75000 24618 2019925433 525828 5 901 1 15001 = 282769258215842005141933698644184 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally46 : SecantCost.tally 75000 24618 2019925433 525828 3000 1 15001 = 22964460042865301312419004889264 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b46 : Wide.Book := ⟨PeakGrid.plan46,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,282769258215842005141933698644184,233863991549338920,294296306505714622598213856,3024,5741115010716325328104751222316⟩
theorem c46 : b46.Checked := ⟨valid75000_54946,PeakGrid.audit46,newDrift46,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5741115010716325328104751222316 ≤ 22964460042865301312419004889264 by decide) newTally46.symm⟩
theorem newDrift47 : drift 75000 24618 2019925433 503164 5 901 2 15001 = 268524411855095329544607903068568 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally47 : SecantCost.tally 75000 24618 2019925433 503164 3000 2 15001 = 21771732277037877767227614948288 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b47 : Wide.Book := ⟨PeakGrid.plan47,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,268524411855095329544607903068568,233863991549338920,266832704157591636239171296,3024,5442933069259469441806903737072⟩
theorem c47 : b47.Checked := ⟨valid75000_54946,PeakGrid.audit47,newDrift47,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5442933069259469441806903737072 ≤ 21771732277037877767227614948288 by decide) newTally47.symm⟩
theorem newDrift48 : drift 75000 24618 2019925433 480499 5 901 3 15001 = 254279023983980997557251370017302 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally48 : SecantCost.tally 75000 24618 2019925433 480499 3000 3 15001 = 20578960468293130555100594933592 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b48 : Wide.Book := ⟨PeakGrid.plan48,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,254279023983980997557251370017302,233863991549338920,245098126029816694505849024,3024,5144740117073282638775148733398⟩
theorem c48 : b48.Checked := ⟨valid75000_54946,PeakGrid.audit48,newDrift48,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5144740117073282638775148733398 ≤ 20578960468293130555100594933592 by decide) newTally48.symm⟩
theorem newDrift49 : drift 75000 24618 2019925433 475965 5 901 4 15001 = 249851760588844673217196007976186 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally49 : SecantCost.tally 75000 24618 2019925433 475965 3000 4 15001 = 20184730793543788552882441536216 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b49 : Wide.Book := ⟨PeakGrid.plan49,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,249851760588844673217196007976186,233863991549338920,247058189187245513391836672,3024,5046182698385947138220610384054⟩
theorem c49 : b49.Checked := ⟨valid75000_54946,PeakGrid.audit49,newDrift49,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5046182698385947138220610384054 ≤ 20184730793543788552882441536216 by decide) newTally49.symm⟩
theorem newDrift50 : drift 75000 24618 2019925433 545869 5 901 5 15001 = 285733445941314709985176858369770 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally50 : SecantCost.tally 75000 24618 2019925433 545869 3000 5 15001 = 23068967798533565905095715708200 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b50 : Wide.Book := ⟨PeakGrid.plan50,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,285733445941314709985176858369770,233863991549338920,287215356947465467924983808,3024,5767241949633391476273928927050⟩
theorem c50 : b50.Checked := ⟨valid75000_54946,PeakGrid.audit50,newDrift50,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5767241949633391476273928927050 ≤ 23068967798533565905095715708200 by decide) newTally50.symm⟩
theorem newDrift51 : drift 75000 24618 2019925433 540621 5 901 6 15001 = 280919544143671723163174938714554 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally51 : SecantCost.tally 75000 24618 2019925433 540621 3000 6 15001 = 22643291480815125710837689674744 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b51 : Wide.Book := ⟨PeakGrid.plan51,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,280919544143671723163174938714554,233863991549338920,283459765803884541455970400,3024,5660822870203781427709422418686⟩
theorem c51 : b51.Checked := ⟨valid75000_54946,PeakGrid.audit51,newDrift51,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5660822870203781427709422418686 ≤ 22643291480815125710837689674744 by decide) newTally51.symm⟩
theorem newDrift52 : drift 75000 24618 2019925433 535372 5 901 7 15001 = 276105100835661079951142281583688 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally52 : SecantCost.tally 75000 24618 2019925433 535372 3000 7 15001 = 22217571120179361849644033567568 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b52 : Wide.Book := ⟨PeakGrid.plan52,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,276105100835661079951142281583688,233863991549338920,275174824140648932547556000,3024,5554392780044840462411008391892⟩
theorem c52 : b52.Checked := ⟨valid75000_54946,PeakGrid.audit52,newDrift52,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5554392780044840462411008391892 ≤ 22217571120179361849644033567568 by decide) newTally52.symm⟩
theorem newDrift53 : drift 75000 24618 2019925433 532747 5 901 8 15001 = 272711580732380804179764760558422 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally53 : SecantCost.tally 75000 24618 2019925433 532747 3000 8 15001 = 21907419374600900027543690901672 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b53 : Wide.Book := ⟨PeakGrid.plan53,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,272711580732380804179764760558422,233863991549338920,278630704329901183728096704,3024,5476854843650225006885922725418⟩
theorem c53 : b53.Checked := ⟨valid75000_54946,PeakGrid.audit53,newDrift53,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5476854843650225006885922725418 ≤ 21907419374600900027543690901672 by decide) newTally53.symm⟩
theorem newDrift54 : drift 75000 24618 2019925433 530123 5 901 9 15001 = 269318602139468184798417977008806 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally54 : SecantCost.tally 75000 24618 2019925433 530123 3000 9 15001 = 21597311671939761872378978309496 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b54 : Wide.Book := ⟨PeakGrid.plan54,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,269318602139468184798417977008806,233863991549338920,282651198128490215825278208,3024,5399327917984940468094744577374⟩
theorem c54 : b54.Checked := ⟨valid75000_54946,PeakGrid.audit54,newDrift54,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5399327917984940468094744577374 ≤ 21597311671939761872378978309496 by decide) newTally54.symm⟩
theorem newDrift55 : drift 75000 24618 2019925433 470981 5 901 10 15001 = 235320540587351713659850544672490 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally55 : SecantCost.tally 75000 24618 2019925433 470981 3000 10 15001 = 18797986367979615849273759210360 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b55 : Wide.Book := ⟨PeakGrid.plan55,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,235320540587351713659850544672490,233863991549338920,209807691286362766013896672,3024,4699496591994903962318439802590⟩
theorem c55 : b55.Checked := ⟨valid75000_54946,PeakGrid.audit55,newDrift55,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 4699496591994903962318439802590 ≤ 18797986367979615849273759210360 by decide) newTally55.symm⟩
theorem newDrift56 : drift 75000 24618 2019925433 468638 5 901 11 15001 = 232079726407750539877140991780524 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally56 : SecantCost.tally 75000 24618 2019925433 468638 3000 11 15001 = 18500254725086428103021097333504 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b56 : Wide.Book := ⟨PeakGrid.plan56,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,232079726407750539877140991780524,233863991549338920,213854367895227489140608896,3024,4625063681271607025755274333376⟩
theorem c56 : b56.Checked := ⟨valid75000_54946,PeakGrid.audit56,newDrift56,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 4625063681271607025755274333376 ≤ 18500254725086428103021097333504 by decide) newTally56.symm⟩
theorem newDrift57 : drift 75000 24618 2019925433 520614 5 901 12 15001 = 258253213888876816174060378720908 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally57 : SecantCost.tally 75000 24618 2019925433 520614 3000 12 15001 = 20594890308297504633258409853328 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b57 : Wide.Book := ⟨PeakGrid.plan57,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,258253213888876816174060378720908,233863991549338920,238428659960532072533656288,3024,5148722577074376158314602463332⟩
theorem c57 : b57.Checked := ⟨valid75000_54946,PeakGrid.audit57,newDrift57,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 5148722577074376158314602463332 ≤ 20594890308297504633258409853328 by decide) newTally57.symm⟩
theorem newDrift58 : drift 75000 24618 2019925433 487384 5 901 13 15001 = 238286768983472723511962415427392 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally58 : SecantCost.tally 75000 24618 2019925433 487384 3000 13 15001 = 18936805078028216246199660986832 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b58 : Wide.Book := ⟨PeakGrid.plan58,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,238286768983472723511962415427392,233863991549338920,214238268892916860415332400,3024,4734201269507054061549915246708⟩
theorem c58 : b58.Checked := ⟨valid75000_54946,PeakGrid.audit58,newDrift58,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 4734201269507054061549915246708 ≤ 18936805078028216246199660986832 by decide) newTally58.symm⟩
theorem newDrift59 : drift 75000 24618 2019925433 508651 5 901 14 15001 = 247831014584238918354964662631926 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally59 : SecantCost.tally 75000 24618 2019925433 508651 3000 14 15001 = 19678926713146804850173039639176 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b59 : Wide.Book := ⟨PeakGrid.plan59,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,247831014584238918354964662631926,233863991549338920,256567411696849029126766908,3024,4919731678286701212543259909794⟩
theorem c59 : b59.Checked := ⟨valid75000_54946,PeakGrid.audit59,newDrift59,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 4919731678286701212543259909794 ≤ 19678926713146804850173039639176 by decide) newTally59.symm⟩
theorem newDrift60 : drift 75000 24618 2019925433 471432 5 901 15 15001 = 225704484822253485860254908970560 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally60 : SecantCost.tally 75000 24618 2019925433 471432 3000 15 15001 = 17845154285673409056885926703600 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b60 : Wide.Book := ⟨PeakGrid.plan60,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,225704484822253485860254908970560,233863991549338920,229166570424254835002621884,3024,4461288571418352264221481675900⟩
theorem c60 : b60.Checked := ⟨valid75000_54946,PeakGrid.audit60,newDrift60,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 4461288571418352264221481675900 ≤ 17845154285673409056885926703600 by decide) newTally60.symm⟩
theorem newDrift61 : drift 75000 24618 2019925433 471432 5 901 16 15001 = 223732429434071233919563261526544 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally61 : SecantCost.tally 75000 24618 2019925433 471432 3000 16 15001 = 17650615198069572940814527552704 := tally75000.calcTally (by decide) (by decide) (by decide +kernel)
def b61 : Wide.Book := ⟨PeakGrid.plan61,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,223732429434071233919563261526544,233863991549338920,234739541522002851789145600,3024,4412653799517393235203631888176⟩
theorem c61 : b61.Checked := ⟨valid75000_54946,PeakGrid.audit61,newDrift61,tail75000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 4412653799517393235203631888176 ≤ 17650615198069572940814527552704 by decide) newTally61.symm⟩
theorem newDrift62 : drift 75000 24618 2019925433 257665 5 901 17 15001 = 106003327283085454278213656808978 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
def b62 : Uniform.Book := ⟨PeakGrid.plan62,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,106003327283085454278213656808978,233863991549338920,80965438875011188080848856⟩
theorem c62 : b62.Checked := ⟨valid75000_54946,PeakGrid.audit62,newDrift62,tail75000,by decide +kernel⟩
theorem newDrift63 : drift 75000 24618 2019925433 292021 5 901 19 15001 = 120663346697923886292847075352346 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide +kernel)
def b63 : Uniform.Book := ⟨PeakGrid.plan63,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,120663346697923886292847075352346,233863991549338920,103375877610482417327273600⟩
theorem c63 : b63.Checked := ⟨valid75000_54946,PeakGrid.audit63,newDrift63,tail75000,by decide +kernel⟩
theorem newDrift64 : drift 75000 24618 2019925433 272662 5 901 21 12984 = 106244628561792699364224830524596 := part850_75000_12983.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b64 : Uniform.Book := ⟨PeakGrid.plan64,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,106244628561792699364224830524596,233863991549338920,86767250038490011384262400⟩
theorem c64 : b64.Checked := ⟨valid75000_54946,PeakGrid.audit64,newDrift64,tail75000,by decide +kernel⟩
theorem newDrift65 : drift 75000 24618 2019925433 272662 5 901 25 10907 = 98595140444998643058061373635956 := part850_75000_10906.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b65 : Uniform.Book := ⟨PeakGrid.plan65,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,98595140444998643058061373635956,233863991549338920,105801422415129569482319872⟩
theorem c65 : b65.Checked := ⟨valid75000_54946,PeakGrid.audit65,newDrift65,tail75000,by decide +kernel⟩
theorem newDrift66 : drift 75000 24618 2019925433 272662 5 901 29 9403 = 91512037526551268237188379465892 := part850_75000_9402.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b66 : Uniform.Book := ⟨PeakGrid.plan66,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,91512037526551268237188379465892,233863991549338920,135323222978521437747991488⟩
theorem c66 : b66.Checked := ⟨valid75000_54946,PeakGrid.audit66,newDrift66,tail75000,by decide +kernel⟩
theorem newDrift67 : drift 75000 24618 2019925433 263800 5 901 33 7994 = 80749891205207067737742440454324 := peak850_75000_7993.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b67 : Uniform.Book := ⟨PeakGrid.plan67,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,80749891205207067737742440454324,233863991549338920,131544868239718139594493952⟩
theorem c67 : b67.Checked := ⟨valid75000_54946,PeakGrid.audit67,newDrift67,tail75000,by decide +kernel⟩
theorem newDrift68 : drift 75000 24618 2019925433 269254 5 901 41 6568 = 72756197222918848591108430128764 := peak850_75000_6567.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b68 : Uniform.Book := ⟨PeakGrid.plan68,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,72756197222918848591108430128764,233863991549338920,159515171196973833752313600⟩
theorem c68 : b68.Checked := ⟨valid75000_54946,PeakGrid.audit68,newDrift68,tail75000,by decide +kernel⟩
theorem newDrift69 : drift 75000 24618 2019925433 309301 5 901 49 6313 = 81377294934695771714063115743232 := peak850_75000_6312.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b69 : Uniform.Book := ⟨PeakGrid.plan69,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,81377294934695771714063115743232,233863991549338920,175408923340076111318841600⟩
theorem c69 : b69.Checked := ⟨valid75000_54946,PeakGrid.audit69,newDrift69,tail75000,by decide +kernel⟩
theorem newDrift70 : drift 75000 24618 2019925433 320651 5 901 57 5626 = 77852028430080941056324858114776 := peak850_75000_5625.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b70 : Uniform.Book := ⟨PeakGrid.plan70,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,77852028430080941056324858114776,233863991549338920,192462439639543865022067200⟩
theorem c70 : b70.Checked := ⟨valid75000_54946,PeakGrid.audit70,newDrift70,tail75000,by decide +kernel⟩
theorem newDrift71 : drift 75000 24618 2019925433 326172 5 901 61 5348 = 76347283511883526698838561545420 := peak850_75000_5347.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b71 : Uniform.Book := ⟨PeakGrid.plan71,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,76347283511883526698838561545420,233863991549338920,207079314776396031871283200⟩
theorem c71 : b71.Checked := ⟨valid75000_54946,PeakGrid.audit71,newDrift71,tail75000,by decide +kernel⟩
theorem newDrift72 : drift 75000 24618 2019925433 338442 5 901 65 5207 = 77693932761004995740705672887056 := peak850_75000_5206.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b72 : Uniform.Book := ⟨PeakGrid.plan72,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,77693932761004995740705672887056,233863991549338920,222122201879333128805913600⟩
theorem c72 : b72.Checked := ⟨valid75000_54946,PeakGrid.audit72,newDrift72,tail75000,by decide +kernel⟩
theorem newDrift73 : drift 75000 24618 2019925433 350712 5 901 69 5083 = 79091103785377422441972275494488 := peak850_75000_5082.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b73 : Uniform.Book := ⟨PeakGrid.plan73,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,79091103785377422441972275494488,233863991549338920,227596610284799593448038400⟩
theorem c73 : b73.Checked := ⟨valid75000_54946,PeakGrid.audit73,newDrift73,tail75000,by decide +kernel⟩
theorem newDrift74 : drift 75000 24618 2019925433 377204 5 901 73 5168 = 86106922293526234266683443438728 := part850_75000_5167.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b74 : Uniform.Book := ⟨PeakGrid.plan74,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,86106922293526234266683443438728,233863991549338920,294927285471011671414809600⟩
theorem c74 : b74.Checked := ⟨valid75000_54946,PeakGrid.audit74,newDrift74,tail75000,by decide +kernel⟩
theorem newDrift75 : drift 75000 24618 2019925433 381793 5 901 75 5091 = 86198112269271094493790342764298 := part850_75000_5090.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b75 : Uniform.Book := ⟨PeakGrid.plan75,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,86198112269271094493790342764298,233863991549338920,299325343625782607806579200⟩
theorem c75 : b75.Checked := ⟨valid75000_54946,PeakGrid.audit75,newDrift75,tail75000,by decide +kernel⟩
theorem newDrift76 : drift 75000 24618 2019925433 386381 5 901 77 5018 = 86308046637391207662903638500512 := part850_75000_5017.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b76 : Uniform.Book := ⟨PeakGrid.plan76,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,86308046637391207662903638500512,233863991549338920,303743148125396356163852800⟩
theorem c76 : b76.Checked := ⟨valid75000_54946,PeakGrid.audit76,newDrift76,tail75000,by decide +kernel⟩
theorem newDrift77 : drift 75000 24618 2019925433 390969 5 901 79 4949 = 86435948041979622617690376914970 := part850_75000_4948.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b77 : Uniform.Book := ⟨PeakGrid.plan77,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,86435948041979622617690376914970,233863991549338920,300552110876935746922419200⟩
theorem c77 : b77.Checked := ⟨valid75000_54946,PeakGrid.audit77,newDrift77,tail75000,by decide +kernel⟩
theorem newDrift78 : drift 75000 24618 2019925433 393262 5 901 80 4916 = 86505909966411915490119441435924 := part850_75000_4915.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b78 : Uniform.Book := ⟨PeakGrid.plan78,x75000_54946,4105,2019925433,901,3000,1008,827,0,770,86505909966411915490119441435924,233863991549338920,302857231485796839531904000⟩
theorem c78 : b78.Checked := ⟨valid75000_54946,PeakGrid.audit78,newDrift78,tail75000,by decide +kernel⟩
theorem newDrift79 : drift 75000 24618 2019925433 379735 5 901 81 4689 = 80591717521466082157778066854944 := peak850_75000_4688.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b79 : Uniform.Book := ⟨PeakGrid.plan79,x75000_54946,4105,2019925433,901,3000,1008,827,0,980,80591717521466082157778066854944,233863991549338920,199062239212304564148505600⟩
theorem c79 : b79.Checked := ⟨valid75000_54946,PeakGrid.audit79,newDrift79,tail75000,by decide +kernel⟩
theorem newDrift80 : drift 75000 24618 2019925433 420070 5 901 91 4617 = 88106875394966505975417714018804 := part850_75000_4616.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b80 : Uniform.Book := ⟨PeakGrid.plan80,x75000_54946,4105,2019925433,901,3000,1008,827,0,980,88106875394966505975417714018804,233863991549338920,293183199354261621910758400⟩
theorem c80 : b80.Checked := ⟨valid75000_54946,PeakGrid.audit80,newDrift80,tail75000,by decide +kernel⟩
theorem col1_0 : PeakColumn7116 1008 1165 827 0 770 980 901 3000 :=
  ⟨(Wide.Catalog.Row.extend 8 (Wide.Catalog.Row.extend 4 (Wide.Catalog.Row.extend 2 (Wide.Catalog.Row.extend 1 (Wide.Catalog.Row.single c46) (Wide.Catalog.Row.single c47)) (Wide.Catalog.Row.extend 3 (Wide.Catalog.Row.single c48) (Wide.Catalog.Row.single c49))) (Wide.Catalog.Row.extend 6 (Wide.Catalog.Row.extend 5 (Wide.Catalog.Row.single c50) (Wide.Catalog.Row.single c51)) (Wide.Catalog.Row.extend 7 (Wide.Catalog.Row.single c52) (Wide.Catalog.Row.single c53)))) (Wide.Catalog.Row.extend 12 (Wide.Catalog.Row.extend 10 (Wide.Catalog.Row.extend 9 (Wide.Catalog.Row.single c54) (Wide.Catalog.Row.single c55)) (Wide.Catalog.Row.extend 11 (Wide.Catalog.Row.single c56) (Wide.Catalog.Row.single c57))) (Wide.Catalog.Row.extend 14 (Wide.Catalog.Row.extend 13 (Wide.Catalog.Row.single c58) (Wide.Catalog.Row.single c59)) (Wide.Catalog.Row.extend 15 (Wide.Catalog.Row.single c60) (Wide.Catalog.Row.single c61))))),
   (Uniform.Catalog.Row.extend 56 (Uniform.Catalog.Row.extend 28 (Uniform.Catalog.Row.extend 20 (Uniform.Catalog.Row.extend 18 (Uniform.Catalog.Row.single c62) (Uniform.Catalog.Row.single c63)) (Uniform.Catalog.Row.extend 24 (Uniform.Catalog.Row.single c64) (Uniform.Catalog.Row.single c65))) (Uniform.Catalog.Row.extend 40 (Uniform.Catalog.Row.extend 32 (Uniform.Catalog.Row.single c66) (Uniform.Catalog.Row.single c67)) (Uniform.Catalog.Row.extend 48 (Uniform.Catalog.Row.single c68) (Uniform.Catalog.Row.single c69)))) (Uniform.Catalog.Row.extend 72 (Uniform.Catalog.Row.extend 64 (Uniform.Catalog.Row.extend 60 (Uniform.Catalog.Row.single c70) (Uniform.Catalog.Row.single c71)) (Uniform.Catalog.Row.extend 68 (Uniform.Catalog.Row.single c72) (Uniform.Catalog.Row.single c73))) (Uniform.Catalog.Row.extend 76 (Uniform.Catalog.Row.extend 74 (Uniform.Catalog.Row.single c74) (Uniform.Catalog.Row.single c75)) (Uniform.Catalog.Row.extend 78 (Uniform.Catalog.Row.single c76) (Uniform.Catalog.Row.extend 79 (Uniform.Catalog.Row.single c77) (Uniform.Catalog.Row.single c78)))))),
   (Uniform.Catalog.Row.extend 90 (Uniform.Catalog.Row.single c79) (Uniform.Catalog.Row.single c80))⟩
end Iris71.Geo.Radial.Quintic.Catalog.Ridge
end
