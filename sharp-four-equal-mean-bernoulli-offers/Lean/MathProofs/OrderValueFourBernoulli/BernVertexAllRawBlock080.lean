import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111010110 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 2872964607) (.splitE (.splitP .sym .sym) (.splitP .sym .sym))) .sym))
theorem AllVertexPart_r111010110 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111010110 _ (by decide +kernel)
#print axioms AllVertexPart_r111010110
private def cert_AllVertexPart_r111010111 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 2881355263) (.splitE (.splitP .sym .sym) .sym)) .sym))
theorem AllVertexPart_r111010111 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111010111 _ (by decide +kernel)
#print axioms AllVertexPart_r111010111
end FourBernoulliIntervals
