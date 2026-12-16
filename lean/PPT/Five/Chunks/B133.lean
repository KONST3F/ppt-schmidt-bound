import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨9/512,5/256,49/60,791/960,65/128,135/256⟩ := coverOfChecked ⟨decode "BDXbbXaaDca", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨9/512,5/256,49/60,791/960,135/256,35/64⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,5/256,49/60,791/960,65/128,35/64⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨9/512,5/256,791/960,133/160,65/128,35/64⟩ := coverOfChecked ⟨decode "XBDaaaBba", by decide +kernel⟩
theorem frontier176 : LocalCover 1 ⟨9/512,5/256,49/60,133/160,65/128,35/64⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
