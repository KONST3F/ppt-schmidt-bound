import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨17/1024,9/512,49/60,105/128,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDbbDbaBDbab", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨17/1024,9/512,105/128,791/960,135/256,35/64⟩ := coverOfChecked ⟨decode "Xcb", by decide +kernel⟩
theorem frontier174 : LocalCover 1 ⟨17/1024,9/512,49/60,791/960,135/256,35/64⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,791/960,133/160,65/128,135/256⟩ := coverOfChecked ⟨decode "DXBDaabBDaaaXaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨17/1024,9/512,791/960,133/160,65/128,135/256⟩ := coverOfChecked ⟨decode "DXaaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,65/128,135/256⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,135/256,35/64⟩ := coverOfChecked ⟨decode "BDXBbabaDba", by decide +kernel⟩
theorem frontier175 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,65/128,35/64⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
end PPT.Five
