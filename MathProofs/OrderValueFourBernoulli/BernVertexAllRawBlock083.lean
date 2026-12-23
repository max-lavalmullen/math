import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110111000011 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1723203071) (.vertex 4022205951)) (.splitZ (.vertex 603321855) (.vertex 2872964607))) (.splitQ (.splitZ (.vertex 1153432063) (.vertex 3451517439)) (.splitZ (.vertex 4294967295) (.vertex 2302279679))))
theorem AllVertexPart_r1110111000011 : eq4AllCover ⟨⟨228698418577408,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110111000011 _ (by decide +kernel)
#print axioms AllVertexPart_r1110111000011
private def cert_AllVertexPart_r111011100010 : BernAllVtxCert := (.vertex 846723071)
theorem AllVertexPart_r111011100010 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨246290604621824,281474976710656⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011100010 _ (by decide +kernel)
#print axioms AllVertexPart_r111011100010
end FourBernoulliIntervals
