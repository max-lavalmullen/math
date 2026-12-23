import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011110001 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.vertex 2684354559) (.splitP (.vertex 3221225471) .sym)) .sym) (.vertex 2608855039)) .sym)
theorem AllVertexPart_r011110001 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011110001 _ (by decide +kernel)
#print axioms AllVertexPart_r011110001
private def cert_AllVertexPart_r01111001 : BernAllVtxCert := .sym
theorem AllVertexPart_r01111001 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01111001 _ (by decide +kernel)
#print axioms AllVertexPart_r01111001
private def cert_AllVertexPart_r0111101 : BernAllVtxCert := (.splitZ (.splitE (.splitP .sym .sym) (.splitP .sym .sym)) .sym)
theorem AllVertexPart_r0111101 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0111101 _ (by decide +kernel)
#print axioms AllVertexPart_r0111101
private def cert_AllVertexPart_r011111 : BernAllVtxCert := .sym
theorem AllVertexPart_r011111 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011111 _ (by decide +kernel)
#print axioms AllVertexPart_r011111
end FourBernoulliIntervals
