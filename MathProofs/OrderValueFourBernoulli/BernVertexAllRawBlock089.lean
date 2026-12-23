import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1111001 : BernAllVtxCert := (.splitZ (.splitE (.splitP .sym .sym) (.splitP .sym .sym)) .sym)
theorem AllVertexPart_r1111001 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1111001 _ (by decide +kernel)
#print axioms AllVertexPart_r1111001
private def cert_AllVertexPart_r111101 : BernAllVtxCert := .sym
theorem AllVertexPart_r111101 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111101 _ (by decide +kernel)
#print axioms AllVertexPart_r111101
private def cert_AllVertexPart_r1111100 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ .sym (.vertex 2881355263)) .sym) .sym) .sym)
theorem AllVertexPart_r1111100 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1111100 _ (by decide +kernel)
#print axioms AllVertexPart_r1111100
private def cert_AllVertexPart_r1111101 : BernAllVtxCert := (.splitZ (.splitE (.splitP .sym .sym) (.splitP .sym .sym)) .sym)
theorem AllVertexPart_r1111101 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1111101 _ (by decide +kernel)
#print axioms AllVertexPart_r1111101
end FourBernoulliIntervals
