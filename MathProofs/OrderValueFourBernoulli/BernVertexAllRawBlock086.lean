import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r11101110101 : BernAllVtxCert := (.splitZ (.vertex 603321855) (.vertex 2872964607))
theorem AllVertexPart_r11101110101 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨211106232532992,246290604621824⟩,⟨246290604621824,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101110101 _ (by decide +kernel)
#print axioms AllVertexPart_r11101110101
private def cert_AllVertexPart_r11101110110 : BernAllVtxCert := (.splitZ (.vertex 1153432063) (.vertex 3451517439))
theorem AllVertexPart_r11101110110 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨246290604621824,281474976710656⟩,⟨211106232532992,246290604621824⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101110110 _ (by decide +kernel)
#print axioms AllVertexPart_r11101110110
private def cert_AllVertexPart_r1110111011100 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1995964415) (.vertex 4294967295)) (.splitZ (.vertex 846723071) (.vertex 3145725951))) (.splitQ (.splitZ (.vertex 1425275903) (.vertex 3724278783)) (.splitZ (.vertex 510915583) (.vertex 2575037439))))
theorem AllVertexPart_r1110111011100 : eq4AllCover ⟨⟨246290604621824,263882790666240⟩,⟨246290604621824,281474976710656⟩,⟨246290604621824,281474976710656⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110111011100 _ (by decide +kernel)
#print axioms AllVertexPart_r1110111011100
private def cert_AllVertexPart_r11101110111010 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1723203071) (.vertex 4022205951)) (.splitZ (.vertex 603321855) (.vertex 2872964607)))
theorem AllVertexPart_r11101110111010 : eq4AllCover ⟨⟨263882790666240,281474976710656⟩,⟨246290604621824,263882790666240⟩,⟨246290604621824,281474976710656⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101110111010 _ (by decide +kernel)
#print axioms AllVertexPart_r11101110111010
end FourBernoulliIntervals
